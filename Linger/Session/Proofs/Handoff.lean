module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Handoff
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Session
import all Terminal.Proofs.Vt
import all Linger.Session.Proofs.Ending
import Linger.Session.Proofs.Machine
import Std.Data.String.ToNat
public import Linger.Session.CoreSpec

/-! # The handoff round trip

The headlines `formats_round_trip` and `upgrade_continues` (`Challenge.lean`, parts 4 and 8) rest on
`decode_encode`, `encode_header`, `decode_unknown`, `saveAt_isSome`, `saveAt_load`,
`saveAt_continues`, `takes_eq` and `proceeds_iff` below. Each field codec inverts its writer
whatever follows it (`RT`), as the checkpoint's do;
the terminal's inverts its writer for a terminal a live session can hold whose parser is quiet,
since the checkpoint codec it goes through forgets a partial sequence, and the scanner's for a
scanner outside any sequence, the one state a daemon hands over (`rt_scan_ground`).

What a new image takes is `load`: `decode`, then a refusal of a session no daemon hands over
(`valid`), whose checks are twins of the invariants every state a daemon runs keeps
(`bounded_iff`, `held_iff`). A loaded session keeps them (`load_valid`, `load_wf`), so its trace
does (`reach_kept`), and every handoff a daemon writes loads (`reach_load_encode`). A daemon
writes one only through `save`, exactly when the handoff loses nothing of the trace that reached
its state (`saveAt_isSome`); the new image loads it as that very state (`saveAt_load`), and so
goes on as the old one would on every later trace (`saveAt_continues`). -/

namespace Linger.Session.Handoff

open Terminal
open Linger.Session.Checkpoint

/-- The formats this version reads, one by one. -/
theorem formats_eq : formats = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

theorem rt_byte : RT wByte rByte := fun _ _ => rfl

theorem rt_bytes : RT wBytes rBytes := fun bs rest => rt_list rt_byte bs rest

theorem rt_u32 : RT wU32 rU32 := by
  intro n rest
  simp only [wU32, rU32, rt_nat, Option.bind_eq_bind, Option.bind_some, UInt32.ofNat_toNat]

theorem rt_outcome : RT wOutcome rOutcome := by
  intro o rest
  cases o <;> rfl

theorem rt_ending : RT wEnding rEnding := by
  intro e rest
  cases e with
  | program o => simp only [wEnding, rEnding, List.cons_append, rt_outcome, Option.map_some]
  | saved _ => rfl
  | dismissed => rfl

theorem rt_mode : RT wMode rMode := by
  intro m rest
  cases m <;> rfl

theorem rt_decoder : RT wDecoder rDecoder := by
  intro d rest
  simp only [wDecoder, rDecoder, List.append_assoc, rt_bytes, rt_bool, Option.bind_eq_bind,
    Option.bind_some]

/-- A connection's record that is not marked as attached during a string (`Peer.joined`) and holds
no part of a paste (`Peer.held`) reads back as it was, whatever follows it: a handoff keeps no mark
and no paste, since a daemon hands a session over only outside a string, where no record is marked,
and while no record holds part of a paste. -/
theorem rt_client (c : Peer) (unjoined : c.joined = false) (unheld : c.held = "")
    (rest : List UInt8) : rClient version (wClient c ++ rest) = some (c, rest) := by
  cases c
  dsimp only at unjoined unheld
  subst unjoined unheld
  simp only [wClient, rClient, List.append_assoc, rt_nat, rt_u32, rt_bool, rt_mode, rt_decoder,
    version, Nat.reduceLT, Option.bind_eq_bind, Option.bind_some, List.isEmpty_nil, Bool.not_false,
    Bool.and_self, ↓reduceIte]

/-- A counted list of elements, each of which its reader inverts while it meets `P`, reads back as
it was, whatever follows it. -/
theorem rt_listAux_of {α : Type} {w : α → List UInt8} {r : R α} {P : α → Prop}
    (h : ∀ x, P x → ∀ rest, r (w x ++ rest) = some (x, rest)) :
    ∀ (l : List α),
      (∀ x ∈ l, P x) →
        ∀ rest : List UInt8, rListAux r l.length (l.flatMap w ++ rest) = some (l, rest) := by
  intro l
  induction l with
  | nil =>
    intro _ rest
    rfl
  | cons x xs ih =>
    intro hl rest
    simp only [List.flatMap_cons, List.length_cons, rListAux, List.append_assoc,
      h x (hl x List.mem_cons_self), ih (fun y hy => hl y (List.mem_cons_of_mem x hy)),
      Option.bind_eq_bind, Option.bind_some]

/-- A list of elements, each of which its reader inverts while it meets `P`, reads back as it was,
whatever follows it. -/
theorem rt_list_of {α : Type} {w : α → List UInt8} {r : R α} {P : α → Prop}
    (h : ∀ x, P x → ∀ rest, r (w x ++ rest) = some (x, rest)) (l : List α) (hl : ∀ x ∈ l, P x)
    (rest : List UInt8) : rList r (wList w l ++ rest) = some (l, rest) := by
  unfold wList rList
  simp only [List.append_assoc, rt_nat, Option.bind_eq_bind, Option.bind_some]
  exact rt_listAux_of h l hl rest

/-- A scanner outside any sequence, the one state a daemon hands over, reads back as it was,
whatever follows it. -/
theorem rt_scan_ground {sc : Mediation.Scan} (ground : sc = .ground) (rest : List UInt8) :
    rScan (wScan sc ++ rest) = some (sc, rest) := by
  subst ground
  rfl

theorem rt_progress : RT wProgress rProgress := by
  intro p rest
  cases p <;> rfl

theorem rt_cmdline : RT wCmdline rCmdline := by
  intro c rest
  simp only [wCmdline, rCmdline, List.append_assoc, rt_bytes, rt_bool, Option.bind_eq_bind,
    Option.bind_some]

theorem rt_finished : RT wFinished rFinished := by
  intro f rest
  simp only [wFinished, rFinished, List.append_assoc, rt_cmdline, rt_opt rt_nat,
    Option.bind_eq_bind, Option.bind_some]

theorem rt_foreground : RT wForeground rForeground := by
  intro f rest
  simp only [wForeground, rForeground, List.append_assoc, rt_nat, rt_list rt_str, rt_str,
    Option.bind_eq_bind, Option.bind_some]

theorem rt_observation : RT wObservation (rObservation version) := by
  intro o rest
  simp only [wObservation, rObservation, List.append_assoc, rt_nat, rt_bool, rt_opt rt_foreground,
    rt_opt rt_bool, version, Nat.reduceLT, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]

theorem rt_fields : RT wFields rFields := fun kvs rest => rt_list (rt_pair rt_str rt_str) kvs rest

theorem rt_saves : RT wSaves rSaves := by
  intro v rest
  simp only [wSaves, rSaves, List.append_assoc, rt_bool, rt_opt rt_nat, Option.bind_eq_bind,
    Option.bind_some]

/-- The terminal of a live session whose parser is quiet comes back as it was. -/
theorem rTerminal_wTerminal (vt : Vt.Vt) (live : Vt.LiveReachableVt vt) (quiet : vt.quiesce = vt)
    (rest : List UInt8) : rTerminal (wTerminal vt ++ rest) = some (vt, rest) := by
  unfold rTerminal wTerminal
  rw [rt_bytes]
  have back :
    (⟨(Checkpoint.saveBytes { vt, cwd := "", fields := [] }).data.toList.toArray⟩ : ByteArray) =
      Checkpoint.saveBytes { vt, cwd := "", fields := [] } := by
    simp
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [back, loadBytes_saveBytes_live { vt, cwd := "", fields := [] } live]
  simp only [Option.bind_some, quiet]

/-- The state of a live session whose terminal's parser is quiet, whose scanner is outside any
sequence and which marks no connection as attached during a string and holds no part of a paste
comes back as it was, every field. -/
theorem rState_wState (s : State) (live : Vt.LiveReachableVt s.vt) (quiet : s.vt.quiesce = s.vt)
    (ground : s.scan = .ground) (unjoined : ∀ c ∈ s.clients, c.joined = false)
    (unheld : ∀ c ∈ s.clients, c.held = "") (rest : List UInt8) :
    rState version (wState s ++ rest) = some (s, rest) := by
  have clients :
    ∀ rest, rList (rClient 15) (wList wClient s.clients ++ rest) = some (s.clients, rest) :=
    rt_list_of (P := fun c : Peer => c.joined = false ∧ c.held = "")
      (fun c h rest => rt_client c h.1 h.2 rest) s.clients fun c mem =>
      ⟨unjoined c mem, unheld c mem⟩
  unfold rState wState
  simp only [List.append_assoc, rTerminal_wTerminal s.vt live quiet, rt_scan_ground ground, clients,
    rt_fields, rt_opt rt_ending, rt_bool, rt_nat, rt_opt rt_bytes, rt_opt rt_cmdline,
    rt_opt rt_finished, rt_opt rt_nat, rt_opt rt_progress,
    rt_opt (show RT wObservation (rObservation 15) from rt_observation), rt_saves, version,
    Nat.reduceLT, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]

theorem rt_conn : RT wConn rConn := by
  intro c rest
  simp only [wConn, rConn, List.append_assoc, rt_nat, rt_bytes, rt_opt rt_nat, Option.bind_eq_bind,
    Option.bind_some]

theorem rt_world : RT wWorld (rWorld version) := by
  intro w rest
  simp only [wWorld, rWorld, List.append_assoc, rt_nat, rt_pair rt_nat rt_nat, rt_list rt_nat,
    rt_list rt_conn, rt_bytes, rt_bool, rt_opt rt_nat, version, Nat.reduceLT, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some]

/-- **Carried, not rebuilt.** The handoff of a live session whose terminal's parser is quiet, whose
scanner is outside any sequence and which marks no connection as attached during a string and holds
no part of a paste decodes as that session's state and what its daemon kept for it, every field. -/
theorem decode_encode (s : State) (w : World) (live : Vt.LiveReachableVt s.vt)
    (quiet : s.vt.quiesce = s.vt) (ground : s.scan = .ground)
    (unjoined : ∀ c ∈ s.clients, c.joined = false) (unheld : ∀ c ∈ s.clients, c.held = "") :
    decode (encode s w) = some (s, w) := by
  have strip :
    stripHeader (header version ++ (wState s ++ wWorld w)) =
      some (version, wState s ++ wWorld w) := by
    simp [stripHeader, header, magic, version, formats_eq]
  have world := rt_world w []
  rw [List.append_nil] at world
  unfold decode encode
  rw [List.append_assoc, strip]
  simp only [Option.bind_eq_bind, Option.bind_some,
    rState_wState s live quiet ground unjoined unheld, world, List.isEmpty_nil, ↓reduceIte]

/-- A read whose every continuation that succeeds yields a state with terminal `vt` yields one
with terminal `vt`. -/
theorem bind_vt {α : Type} {x : Option α} {f : α → Option (State × List UInt8)} {vt : Vt.Vt}
    {s : State} {r : List UInt8} (h : x.bind f = some (s, r))
    (hf : ∀ a s r, f a = some (s, r) → s.vt = vt) : s.vt = vt := by
  cases x with
  | none => simp at h
  | some a => exact hf a s r h

/-- The terminal a handoff holds is one a live session can hold, its parser quiet: it goes
through the checkpoint codec, whose terminals are. -/
theorem rTerminal_live {l rest : List UInt8} {vt : Vt.Vt} (h : rTerminal l = some (vt, rest)) :
    Vt.LiveReachableVt vt ∧ vt.quiesce = vt := by
  simp only [rTerminal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨blob, l'⟩, -, c, hc, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [Checkpoint.loadBytes_eq] at hc
  exact Checkpoint.load_accepted hc

/-- The state a handoff holds has the terminal its first field holds. -/
theorem rState_vt {v : Nat} {l rest : List UInt8} {s : State} (h : rState v l = some (s, rest)) :
    ∃ l', rTerminal l = some (s.vt, l') := by
  unfold rState at h
  simp only [Option.bind_eq_bind] at h
  cases ht : rTerminal l with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨vt, l1⟩ := p
    rw [ht, Option.bind_some] at h
    dsimp only at h
    suffices e : s.vt = vt by exact ⟨l1, by rw [e]⟩
    repeat'
      (first
        | (refine bind_vt h fun _ _ _ h => ?_)
        | ((try dsimp only at h); split at h))
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]

/-- **Live by construction**: the terminal of every session a handoff decodes to is one a live
session can hold, its parser quiet. -/
theorem decode_live {l : List UInt8} {s : State} {w : World} (h : decode l = some (s, w)) :
    Vt.LiveReachableVt s.vt ∧ s.vt.quiesce = s.vt := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨v, l1⟩, -, ⟨s', l2⟩, hs, ⟨w', l3⟩, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨l', ht⟩ := rState_vt hs
    exact rTerminal_live ht
  · cases h

/-- The scanner check is `Mediation.Scan.Bounded`'s twin. -/
theorem scanFits_iff (sc : Mediation.Scan) : scanFits sc = true ↔ sc.Bounded := by
  induction sc with
  | c1 inner ih => simpa [scanFits, Mediation.Scan.Bounded] using ih
  | _ => simp [scanFits, Mediation.Scan.Bounded]

/-- The bounds check is `Bounded`'s twin. -/
theorem bounded_iff (s : State) : bounded s = true ↔ Bounded s := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, scanFits_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- The connections check is `Held`'s twin. -/
theorem held_iff (s : State) : held s = true ↔ Held s := by
  simp only [held, Held, Ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h c mem => ?_, fun h c mem => ?_⟩
  · have := h c mem
    cases e : c.attached <;> simp_all
  · have := h c mem
    cases e : c.attached <;> simp_all

/-- What `load` takes is what `decode` takes, less the sessions `valid` refuses. -/
theorem load_eq_some {l : List UInt8} {s : State} {w : World} :
    load l = some (s, w) ↔ decode l = some (s, w) ∧ valid s = true := by simp [load]

/-- **A loaded session is one a daemon hands over**: within the bounds every state keeps,
unended, holding its connections as a boot's trace holds them, and its terminal one a live session
can hold, its parser quiet. -/
theorem load_valid {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    Bounded s ∧ s.ended = none ∧ Held s ∧ Vt.LiveReachableVt s.vt ∧ s.vt.quiesce = s.vt := by
  obtain ⟨decoded, ok⟩ := load_eq_some.mp h
  simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨b, e⟩, c⟩ := ok
  exact ⟨(bounded_iff s).mp b, e, (held_iff s).mp c, decode_live decoded⟩

/-- A loaded session has not ended. -/
theorem load_unended {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    s.ended = none := (load_valid h).2.1

/-- A loaded session keeps the daemon's composite invariant. -/
theorem load_wf {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) : WF s :=
  ⟨(load_valid h).1, Vt.good_of_liveReachable (load_valid h).2.2.2.1⟩

/-- **Taken whole**: the handoff of a session a daemon hands over loads as that session and what
the daemon kept for it. -/
theorem load_encode (s : State) (w : World) (live : Vt.LiveReachableVt s.vt)
    (quiet : s.vt.quiesce = s.vt) (ground : s.scan = .ground)
    (unjoined : ∀ c ∈ s.clients, c.joined = false) (unheld : ∀ c ∈ s.clients, c.held = "")
    (bounded : Bounded s) (held : Held s) (unended : s.ended = none) :
    load (encode s w) = some (s, w) := by
  refine load_eq_some.mpr ⟨decode_encode s w live quiet ground unjoined unheld, ?_⟩
  simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none]
  exact ⟨⟨(bounded_iff s).mpr bounded, unended⟩, (held_iff s).mpr held⟩

/-- The start of every trace a daemon runs keeps the bounds, the screen invariant and the
connections a boot's trace holds, and its terminal is one a live session can hold: a boot's
from a live terminal, or a loaded session's. -/
theorem start_kept {o : Origin Vt.Vt} {s : State}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (started : o.start State.boot load = some s) : Bounded s ∧ Held s ∧ LiveVt s := by
  cases o with
  | boot vt fields metadata =>
    simp only [Origin.start, Option.some.injEq] at started
    subst started
    exact
      ⟨(boot_wf vt fields metadata (Vt.good_of_liveReachable (live vt fields metadata rfl))).1,
        boot_held vt fields metadata, live vt fields metadata rfl⟩
  | handed bytes =>
    simp only [Origin.start, Option.map_eq_some_iff] at started
    obtain ⟨⟨s', w⟩, loaded, rfl⟩ := started
    exact ⟨(load_valid loaded).1, (load_valid loaded).2.2.1, (load_valid loaded).2.2.2.1⟩

/-- **Every state a daemon runs keeps the bounds and the connections a boot's trace holds**, from
a boot whose terminal a live session can hold or from a handoff it loaded, and its terminal is
one a live session can hold. -/
theorem reach_kept {o : Origin Vt.Vt} {pre : List Event} {s : State}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (reached : reach State.boot load step o pre = some s) : Bounded s ∧ Held s ∧ LiveVt s := by
  unfold reach at reached
  obtain ⟨s0, started, rfl⟩ := Option.map_eq_some_iff.mp reached
  obtain ⟨bounded, held, alive⟩ := start_kept live started
  rw [trace_step]
  exact
    ⟨run_preserves s0 pre (fun s ev _ h => step_bounded s ev h) bounded, run_held s0 pre held,
      run_vt_live s0 pre alive⟩

/-- A read whose every continuation that succeeds yields an unmarked record yields one. -/
theorem bind_joined {α : Type} {x : Option α} {f : α → Option (Peer × List UInt8)} {c : Peer}
    {r : List UInt8} (h : x.bind f = some (c, r))
    (hf : ∀ a c r, f a = some (c, r) → c.joined = false) : c.joined = false := by
  cases x with
  | none => simp at h
  | some a => exact hf a c r h

/-- A connection's record a handoff holds is not marked as attached during a string
(`Peer.joined`). -/
theorem rClient_joined {v : Nat} {l rest : List UInt8} {c : Peer}
    (h : rClient v l = some (c, rest)) : c.joined = false := by
  unfold rClient at h
  simp only [Option.bind_eq_bind] at h
  repeat'
    (first
      | (refine bind_joined h fun _ _ _ h => ?_)
      | ((try dsimp only at h); split at h))
  all_goals cases h <;> rfl

/-- A read whose every continuation that succeeds yields a record that holds no text of a paste's
pieces yields one. -/
theorem bind_unheld {α : Type} {x : Option α} {f : α → Option (Peer × List UInt8)} {c : Peer}
    {r : List UInt8} (h : x.bind f = some (c, r)) (hf : ∀ a c r, f a = some (c, r) → c.held = "") :
    c.held = "" := by
  cases x with
  | none => simp at h
  | some a => exact hf a c r h

/-- A connection's record a handoff holds holds no text of a paste's pieces (`Peer.held`). -/
theorem rClient_unheld {v : Nat} {l rest : List UInt8} {c : Peer}
    (h : rClient v l = some (c, rest)) : c.held = "" := by
  unfold rClient at h
  simp only [Option.bind_eq_bind] at h
  repeat'
    (first
      | (refine bind_unheld h fun _ _ _ h => ?_)
      | ((try dsimp only at h); split at h))
  all_goals cases h <;> rfl

/-- Each element a counted read yields is one its element reader yields. -/
theorem rListAux_all {α : Type} {r : R α} {P : α → Prop}
    (hr : ∀ {l : List UInt8} {x : α} {rest : List UInt8}, r l = some (x, rest) → P x) (n : Nat)
    {bytes rest : List UInt8} {xs : List α} (h : rListAux r n bytes = some (xs, rest)) :
    ∀ x ∈ xs, P x := by
  induction n generalizing bytes xs with
  | zero =>
    cases h
    exact nofun
  | succ n ih =>
    simp only [rListAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, tail⟩, hx, ⟨ys, tail'⟩, hys, he⟩ := h
    cases he
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact hr hx
    · exact ih hys y mem

/-- Each element a list read yields is one its element reader yields. -/
theorem rList_all {α : Type} {r : R α} {P : α → Prop}
    (hr : ∀ {l : List UInt8} {x : α} {rest : List UInt8}, r l = some (x, rest) → P x)
    {bytes rest : List UInt8} {maxCount : Option Nat} {xs : List α}
    (h : rList r bytes maxCount = some (xs, rest)) : ∀ x ∈ xs, P x := by
  unfold rList at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨n, tail⟩, -, h⟩ := h
  split at h
  · exact rListAux_all hr n h
  · cases h

/-- A read whose every continuation that succeeds yields a state with the records `cs` yields one
with them. -/
theorem bind_clients {α : Type} {x : Option α} {f : α → Option (State × List UInt8)}
    {cs : List Peer} {s : State} {r : List UInt8} (h : x.bind f = some (s, r))
    (hf : ∀ a s r, f a = some (s, r) → s.clients = cs) : s.clients = cs := by
  cases x with
  | none => simp at h
  | some a => exact hf a s r h

/-- The state a handoff holds holds only records its record reader yields (`rClient`). -/
theorem rState_peers {v : Nat} {P : Peer → Prop}
    (hp : ∀ {l : List UInt8} {c : Peer} {rest : List UInt8}, rClient v l = some (c, rest) → P c)
    {l rest : List UInt8} {s : State} (h : rState v l = some (s, rest)) : ∀ c ∈ s.clients, P c := by
  unfold rState at h
  simp only [Option.bind_eq_bind] at h
  cases ht : rTerminal l with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨vt, l1⟩ := p
    rw [ht, Option.bind_some] at h
    dsimp only at h
    cases hs : rScan l1 with
    | none => simp [hs] at h
    | some p =>
      obtain ⟨scan, l2⟩ := p
      rw [hs, Option.bind_some] at h
      dsimp only at h
      cases hl : rList (rClient v) l2 with
      | none => simp [hl] at h
      | some p =>
        obtain ⟨clients, l3⟩ := p
        rw [hl, Option.bind_some] at h
        dsimp only at h
        suffices e : s.clients = clients by
          rw [e]
          exact rList_all hp hl
        repeat'
          (first
            | (refine bind_clients h fun _ _ _ h => ?_)
            | ((try dsimp only at h); split at h))
        all_goals
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]

/-- The state a handoff holds marks no connection as attached during a string. -/
theorem rState_unjoined {v : Nat} {l rest : List UInt8} {s : State}
    (h : rState v l = some (s, rest)) : ∀ c ∈ s.clients, c.joined = false :=
  rState_peers (P := fun c => c.joined = false) rClient_joined h

/-- The state a handoff holds holds no text of a paste's pieces. -/
theorem rState_unheld {v : Nat} {l rest : List UInt8} {s : State}
    (h : rState v l = some (s, rest)) : ∀ c ∈ s.clients, c.held = "" :=
  rState_peers (P := fun c => c.held = "") rClient_unheld h

/-- A loaded session marks no connection as attached during a string (`Peer.joined`). -/
theorem load_gated {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    Gated s := by
  obtain ⟨decoded, -⟩ := load_eq_some.mp h
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at decoded
  obtain ⟨⟨v, l1⟩, -, ⟨s', l2⟩, hs, ⟨w', l3⟩, -, h⟩ := decoded
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fun _ => rState_unjoined hs
  · cases h

/-- A loaded session holds no text of a paste's pieces (`Peer.held`). -/
theorem load_unheld {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    ∀ c ∈ s.clients, c.held = "" := by
  obtain ⟨decoded, -⟩ := load_eq_some.mp h
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at decoded
  obtain ⟨⟨v, l1⟩, -, ⟨s', l2⟩, hs, ⟨w', l3⟩, -, h⟩ := decoded
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact rState_unheld hs
  · cases h

/-- The start of every trace a daemon runs marks a connection as attached during a string only
while its scanner passes one: a boot's holds no connection, and a loaded session's marks none. -/
theorem start_gated {o : Origin Vt.Vt} {s : State} (started : o.start State.boot load = some s) :
    Gated s := by
  cases o with
  | boot vt fields metadata =>
    simp only [Origin.start, Option.some.injEq] at started
    subst started
    exact boot_gated vt fields metadata
  | handed bytes =>
    simp only [Origin.start, Option.map_eq_some_iff] at started
    obtain ⟨⟨s', w⟩, loaded, rfl⟩ := started
    exact load_gated loaded

/-- **Every state a daemon runs marks a connection as attached during a string only while its
scanner passes one** (`Peer.joined`), from a boot or from a handoff it loaded. -/
theorem reach_gated {o : Origin Vt.Vt} {pre : List Event} {s : State}
    (reached : reach State.boot load step o pre = some s) : Gated s := by
  unfold reach at reached
  obtain ⟨s0, started, rfl⟩ := Option.map_eq_some_iff.mp reached
  rw [trace_step]
  exact run_gated s0 pre (start_gated started)

/-- **`load` takes every handoff a daemon writes.** A state a daemon reaches from a boot whose
terminal a live session can hold, or from a handoff it loaded, hands its session over only
unended, with its terminal's parser quiet, its scanner outside any sequence and no connection
holding part of a paste, as `save` asks; its handoff then loads as that state and what the daemon
kept for it. -/
theorem reach_load_encode {o : Origin Vt.Vt} {pre : List Event} {s : State}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (reached : reach State.boot load step o pre = some s) (unended : s.ended = none)
    (quiet : s.vt.quiesce = s.vt) (ground : s.scan = .ground)
    (unheld : ∀ c ∈ s.clients, c.held = "") (w : World) : load (encode s w) = some (s, w) := by
  obtain ⟨bounded, held, alive⟩ := reach_kept live reached
  have unjoined : ∀ c ∈ s.clients, c.joined = false :=
    reach_gated reached
      (by
        rw [ground]; rfl)
  exact load_encode s w alive quiet ground unjoined unheld bounded held unended

/-- A daemon saves a handoff exactly when the handoff loses nothing: the session unended, its
terminal's parser quiet, its scanner outside any sequence, no connection holding part of a paste and
no input owed to its program. -/
theorem save_isSome (s : State) (w : World) :
    (save s w).isSome =
      (s.vt.quiet && s.scan == .ground && s.ended.isNone && s.clients.all (·.held.isEmpty) &&
        w.ptyIn.isEmpty) := by
  unfold save
  split <;> simp_all

/-- What a daemon saves is the handoff of its session and what it kept for it, of a session the
handoff loses nothing of. -/
theorem save_eq_some {s : State} {w : World} {b : List UInt8} (h : save s w = some b) :
    b = encode s w ∧
      s.vt.quiet = true ∧
      s.scan = .ground ∧ s.ended = none ∧ (∀ c ∈ s.clients, c.held = "") ∧ w.ptyIn = [] := by
  unfold save at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at ok
    obtain ⟨⟨⟨⟨quiet, ground⟩, unended⟩, unheld⟩, owed⟩ := ok
    exact
      ⟨(Option.some.inj h).symm, quiet, ground, unended, fun c mem =>
        String.isEmpty_iff.mp (List.all_eq_true.mp unheld c mem), owed⟩
  · cases h

/-- The state a daemon starts from has not ended: a boot's, or a loaded session's. -/
theorem start_unended {o : Origin Vt.Vt} {s : State} (started : o.start State.boot load = some s) :
    s.ended = none := by
  cases o with
  | boot vt fields metadata =>
    simp only [Origin.start, Option.some.injEq] at started
    subst started
    rfl
  | handed bytes =>
    simp only [Origin.start, Option.map_eq_some_iff] at started
    obtain ⟨⟨s', w⟩, loaded, rfl⟩ := started
    exact load_unended loaded

/-- **A daemon saves a handoff exactly when the handoff loses nothing of its trace**: at the state
it reaches from a boot or a handoff, exactly when its terminal's parser is quiet, its scanner is
outside any sequence, no event of the trace ended the session, no connection holds part of a paste
and no input is owed to its program; from a handoff it refuses, never. -/
theorem saveAt_isSome (o : Origin Vt.Vt) (pre : List Event) (w : World) :
    (saveAt State.boot load step save o pre w).isSome =
      ((reach State.boot load step o pre).any
          (fun s =>
            s.terminal.quiet && s.scanner == .ground && Trace.unended pre &&
              s.peers.all (·.held.isEmpty)) &&
        w.ptyIn.isEmpty) := by
  unfold saveAt reach
  cases started : o.start State.boot load with
  | none => rfl
  | some s0 =>
    simp only [Option.map_some, Option.bind_some, Option.any_some]
    rw [save_isSome, trace_ended_isNone, start_unended started]
    simp only [Trace.unended, State.terminal, State.scanner, State.peers, Option.isNone_none,
      Bool.true_and, Bool.and_assoc]

/-- **A handoff a daemon saves loads back as the very state it saved**: from a boot whose terminal
a live session can hold, or from a handoff, the bytes the state a trace reached saves load as that
state and what the daemon kept for it. -/
theorem saveAt_load {o : Origin Vt.Vt} {pre : List Event} {w : World} {b : List UInt8}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (saved : saveAt State.boot load step save o pre w = some b) :
    ∃ s, reach State.boot load step o pre = some s ∧ load b = some (s, w) := by
  unfold saveAt at saved
  obtain ⟨s, reached, saves⟩ := Option.bind_eq_some_iff.mp saved
  obtain ⟨rfl, quiet, ground, unended, unheld, -⟩ := save_eq_some saves
  exact
    ⟨s, reached, reach_load_encode live reached unended (Vt.quiesce_of_quiet quiet) ground unheld w⟩

/-- **A loaded handoff behaves as its source on every continuation**: from a boot whose terminal a
live session can hold, or from a handoff, the new image that loads the bytes the state a trace
reached saves asks on every later trace for the effects the old image would ask for after it, and
reaches the state the old image would reach. -/
theorem saveAt_continues {o : Origin Vt.Vt} {pre : List Event} {w : World} {b : List UInt8}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (saved : saveAt State.boot load step save o pre w = some b) (rest : List Event) :
    traceAfter State.boot load step (.handed b) [] rest =
        traceAfter State.boot load step o pre rest ∧
      reach State.boot load step (.handed b) rest = reach State.boot load step o (pre ++ rest) := by
  obtain ⟨s, reached, loaded⟩ := saveAt_load live saved
  have handed : reach State.boot load step (.handed b) [] = some s := by
    simp [reach, Origin.start, loaded, trace]
  refine ⟨?_, ?_⟩
  · simp only [traceAfter, handed, reached]
  · rw [reach_append, reached]
    simp [reach, Origin.start, loaded]

/-- A world a daemon could hand over, each field zero or empty: the one the kills of
`upgrade_continues` and `formats_round_trip` hand over. -/
def someWorld : World :=
  { listenFd := 0, ptyFd := 0, childPid := 0, signals := (0, 0), locks := [], conns := [],
    ptyIn := [], login := false, asker := 0 }

/-- **A session resumed ended tells a connection that waits**: the handoff of a session a boot
holds with connection 1 open loads, and once its program exits, of an outcome nobody knows, a
`wait` from that connection hears how the session ended. The witness that a new image which resumes
a session that ended, as one taking the old image's exec for its program's exit would, breaks the
ending protocol, though no event it stepped ended the session. -/
theorem ended_after_load :
    ∃ (s : State) (w : World),
      load (encode s w) = some (s, w) ∧
        (step (step s (.childExited .unknown)).1 (.msg 1 .wait)).2.any (·.tells) = true := by
  let s := (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1
  let w : World :=
    { listenFd := 0, ptyFd := 0, childPid := 0, signals := (0, 0), locks := [], conns := [],
      ptyIn := [], login := false, asker := 0 }
  let e := (step s (.childExited .unknown)).1
  have ended : e.ended = some (.program .unknown) := rfl
  have hc : e.client? 1 = some { id := 1 } := rfl
  have loaded : load (encode s w) = some (s, w) :=
    reach_load_encode (o := .boot (Vt.Vt.init 1 1) [] []) (pre := [.connected 1])
      (fun _ _ _ h => by
        cases h; exact .init 1 1)
      rfl rfl (Vt.quiesce_of_quiet rfl) rfl
      (fun c mem => by
        change c ∈ [({ id := 1 } : Peer)] at mem
        rw [List.mem_singleton.mp mem])
      w
  refine ⟨s, w, loaded, ?_⟩
  show (step e (.msg 1 .wait)).2.any (·.tells) = true
  rw [step_msg_some hc]
  unfold onMsg
  simp [ended, Ending.told, Effect.tells]

/-- A handoff begins with the header of the format this version writes. -/
theorem encode_header (s : State) (w : World) :
    (encode s w).take (header version).length = header version := by simp [encode]

/-- A handoff this version saves begins with this version's header, as every one it encodes does
(`encode_header`). -/
theorem save_headed (s : State) (w : World) : (save s w).all (headed version) = true := by
  unfold save
  split <;> simp [headed, encode_header]

/-- A daemon saves no handoff while a connection holds part of a paste, which a handoff does not
write. -/
theorem save_held (s : State) (w : World) (held : (State.peers s).any (!·.held.isEmpty) = true) :
    save s w = none := by
  have some_held : s.clients.all (·.held.isEmpty) = false := by
    obtain ⟨c, mem, kept⟩ := List.any_eq_true.mp held
    cases all : s.clients.all (·.held.isEmpty)
    · rfl
    · simp [List.all_eq_true.mp all c mem] at kept
  unfold save
  simp [some_held]

/-- A handoff of a format this version does not read decodes as nothing, whatever follows. -/
theorem decode_unknown (v : Nat) (rest : List UInt8) (unknown : v ∉ formats) (small : v < 256) :
    decode (header v ++ rest) = none := by
  have byte : (UInt8.ofNat v).toNat = v := by
    simp only [UInt8.toNat_ofNat']
    omega
  have strip : stripHeader (header v ++ rest) = none := by
    simp only [header, magic, List.cons_append, List.nil_append, stripHeader, byte, true_and]
    simp [unknown]
  simp [decode, strip]

/-- **A new image loads no handoff of a format this version does not read**, whatever follows its
header: it decodes as nothing (`decode_unknown`). -/
theorem load_unknown (v : Nat) (rest : List UInt8) (unknown : v ∉ formats) (small : v < 256) :
    load (header v ++ rest) = none := by simp [load, decode_unknown v rest unknown small]

/-- **An upgrade keeps every descriptor its handoff names.** -/
theorem fds_kept (w : World) : ∀ fd ∈ w.fds, fd ∈ kept w := fun _ h => by
  simpa [kept, World.fds] using h

/-- No image loads an empty handoff: it begins with no format. -/
theorem load_nil : load [] = none := rfl

/-- Bytes written one at a time are those bytes. -/
theorem flatMap_wByte (b : List UInt8) : b.flatMap wByte = b := by
  induction b with
  | nil => rfl
  | cons x b ih => simp [List.flatMap_cons, wByte, ih]

/-- A handoff's count is the checkpoint codec's number. -/
theorem count_eq_wNat (n : Nat) : count n = wNat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [count, wNat]
    by_cases h : n < 128
    · simp [h]
    · simp only [h, ↓reduceDIte]
      rw [ih (n / 128) (Nat.div_lt_self (by omega) (by omega))]

/-- The header of a format this version reads strips to that format. -/
theorem stripHeader_header {v : Nat} (hv : v ∈ formats) (rest : List UInt8) :
    stripHeader (header v ++ rest) = some (v, rest) := by
  rw [formats_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
    rfl

/-- **A handoff's terminal is the checkpoint it holds first**: of a handoff of a format this
version reads that loads, the bytes counted after its header load as a checkpoint of the loaded
session's terminal. -/
theorem load_screen {v : Nat} {b rest : List UInt8} {r : State × World} (hv : v ∈ formats)
    (h : load (header v ++ count b.length ++ b ++ rest) = some r) :
    (Checkpoint.loadBytes ⟨b.toArray⟩).map (·.vt) = some r.1.vt := by
  obtain ⟨s, w⟩ := r
  obtain ⟨h, -⟩ := load_eq_some.1 h
  have bytes : count b.length ++ (b ++ rest) = wBytes b ++ rest := by
    rw [count_eq_wNat, wBytes, wList, flatMap_wByte, List.append_assoc]
  have stripped :
    stripHeader (header v ++ count b.length ++ b ++ rest) = some (v, wBytes b ++ rest) := by
    rw [List.append_assoc, List.append_assoc, bytes, stripHeader_header hv]
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨v', l1⟩, hstrip, ⟨s', l2⟩, hs, ⟨w', l3⟩, -, h⟩ := h
  rw [stripped, Option.some.injEq, Prod.mk.injEq] at hstrip
  obtain ⟨rfl, rfl⟩ := hstrip
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨l', ht⟩ := rState_vt hs
    simp only [rTerminal, Option.bind_eq_bind, rt_bytes b rest, Option.bind_some] at ht
    cases hc : Checkpoint.loadBytes ⟨b.toArray⟩ with
    | none => simp [hc] at ht
    | some c =>
      simp only [hc, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ht
      simp [ht.1]
  · cases h

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

/-- A binary answers that it takes a handoff exactly when its own load resumes a session from it. -/
theorem takes_eq (bytes : List UInt8) : takes bytes = (Handoff.load bytes).isSome := rfl

/-- A daemon hands its session over exactly when the probe named the format it writes and the
binary, asked about the handoff written for it, answered that it takes it. -/
theorem proceeds_iff (reported : Option (List Nat)) (taken : Option Bool) :
    proceeds reported taken = true ↔
      (∃ formats, reported = some formats ∧ Handoff.version ∈ formats) ∧ taken = some true := by
  cases reported <;> cases taken <;> simp [proceeds]

/-- **A daemon reads the text a probe printed as the probe gave it**: the UTF-8 of a text spells
that text. -/
theorem answerText_toUTF8 (text : String) : answerText text.toUTF8 = text := by
  have decoded : String.fromUTF8? text.toByteArray = some text := by
    simp only [String.fromUTF8?, text.isValidUTF8, dite_true]
    rfl
  simp [answerText, decoded]

/-- A daemon reads the answer a binary printed as the binary gave it. -/
theorem readTakes_takesLine (took : Bool) : readTakes (takesLine took).toUTF8 = some took := by
  simp only [readTakes, answerText_toUTF8]
  cases took <;> simp [takesLine]

/-- What this binary prints when asked which formats it reads, `Handoff.formats`, separated by
spaces. -/
theorem formatsText_eq : formatsText = "1 2 3 4 5 6 7 8 9 10 11 12 13 14 15" := by
  rw [← String.toList_inj]
  simp [formatsText, Handoff.formats_eq, Nat.repr_of_lt, Nat.repr_of_ge, toString]

/-- The words of the line this binary prints when asked which formats it reads. -/
theorem formats_words :
    ((formatsText ++ "\n").split Char.isWhitespace).toStringList =
      ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15", ""] := by
  rw [formatsText_eq]
  simp [String.toList_split_bool, List.splitOnP_cons_eq_ite_splitOnPPrepend,
    List.splitOnPPrepend_cons_eq_ite]

/-- A word of one decimal digit reads as its number. -/
theorem digit_toNat? (n : Nat) (word : String) (small : n < 10)
    (spelled : word.toList = [Nat.digitChar n]) : word.toNat? = some n := by
  have single : word = String.singleton (Nat.digitChar n) := by
    rw [← String.toList_inj]
    simp [spelled]
  rw [single, ← Nat.repr_of_lt small]
  exact Nat.toNat?_repr n

/-- The word `10`, of the first format whose number takes two digits, reads as its number. -/
theorem ten_toNat? : "10".toNat? = some 10 := by
  have spelled : "10" = Nat.repr 10 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 10

/-- The word `11` reads as its number. -/
theorem eleven_toNat? : "11".toNat? = some 11 := by
  have spelled : "11" = Nat.repr 11 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 11

/-- The word `12` reads as its number. -/
theorem twelve_toNat? : "12".toNat? = some 12 := by
  have spelled : "12" = Nat.repr 12 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 12

/-- The word `13` reads as its number. -/
theorem thirteen_toNat? : "13".toNat? = some 13 := by
  have spelled : "13" = Nat.repr 13 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 13

/-- The word `14` reads as its number. -/
theorem fourteen_toNat? : "14".toNat? = some 14 := by
  have spelled : "14" = Nat.repr 14 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 14

/-- The word `15` reads as its number. -/
theorem fifteen_toNat? : "15".toNat? = some 15 := by
  have spelled : "15" = Nat.repr 15 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 15

/-- **A daemon reads the formats this binary prints as the formats it reads**: the line it prints
when asked, `formatsText` and a newline, names `Handoff.formats`. -/
theorem readFormats_formatsText :
    readFormats (formatsText ++ "\n").toUTF8 = some Handoff.formats := by
  simp only [readFormats]
  rw [answerText_toUTF8, formats_words]
  simp [Handoff.formats_eq, digit_toNat? 1 "1" (by decide) (by simp),
    digit_toNat? 2 "2" (by decide) (by simp), digit_toNat? 3 "3" (by decide) (by simp),
    digit_toNat? 4 "4" (by decide) (by simp), digit_toNat? 5 "5" (by decide) (by simp),
    digit_toNat? 6 "6" (by decide) (by simp), digit_toNat? 7 "7" (by decide) (by simp),
    digit_toNat? 8 "8" (by decide) (by simp), digit_toNat? 9 "9" (by decide) (by simp), ten_toNat?,
    eleven_toNat?, twelve_toNat?, thirteen_toNat?, fourteen_toNat?, fifteen_toNat?]

/-- A daemon holds what it has read of a probe's answer, all of it, exactly while it fits the cap,
and refuses the binary once it passes it. -/
theorem gather_eq_some (held chunk out : ByteArray) :
    gather held chunk = some out ↔ held.size + chunk.size ≤ answerCap ∧ held ++ chunk = out := by
  unfold gather
  split <;> rename_i fits <;> simp [fits]

/-- **A daemon holds no more of a probe's answer than the cap.** -/
theorem gather_size (held chunk out : ByteArray) (h : gather held chunk = some out) :
    out.size ≤ answerCap := by
  obtain ⟨fits, rfl⟩ := (gather_eq_some held chunk out).1 h
  simpa [ByteArray.size_append] using fits

/-- What a daemon reads next of an answer that fits the cap reaches a byte past it and no further,
and is at least a byte, so that only the answer's end reads nothing. -/
theorem room_add (held : ByteArray) (h : held.size ≤ answerCap) :
    held.size + room held = answerCap + 1 := by
  unfold room
  omega

end Linger.Session.Upgrade
