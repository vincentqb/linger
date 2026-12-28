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

The headlines `formats_round_trip` and `upgrade_continues` (`Challenge.lean`, parts 4 and 9) rest on
`decode_encode`, `encode_header`, `decode_unknown`, `pack_eq`, `unpack_eq`, `saveAt_isSome`,
`saveAt_load`, `takes_eq` and `proceeds_iff` below. Each field codec inverts its writer whatever
follows it (`RT`), as the checkpoint's do, the scanner's within a sequence too; the terminal's
inverts its writer for every terminal a live session can hold (`rTerminal_wTerminal`): the
checkpoint codec it goes through forgets a partial sequence, which the terminal then recalls from
what follows the checkpoint (`Vt.recall_begun`).

What a new image takes is `load`: `decode`, then a refusal of a session no daemon hands over
(`valid`), whose checks are twins of the invariants every state a daemon runs keeps (`bounded_iff`,
`held_iff`, `piecesFit_iff`). A loaded session keeps them (`load_valid`, `load_wf`), so its trace
does (`reach_kept`), and every handoff a daemon writes loads (`reach_load_encode`). A daemon writes
one only through `save`, exactly when the session has not ended (`saveAt_isSome`); the new image
loads it as that very state (`saveAt_load`), and so goes on as the old one would on every later
trace. A worker packs and unpacks in byte arrays what `save` and `load` say of the bytes (`pack_eq`,
`unpack_eq`). -/

namespace Linger.Session.Handoff

open Terminal
open Linger.Session.Checkpoint

/-- The formats this version reads, one by one. -/
theorem formats_eq : formats = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := rfl

theorem rt_byte : RT wByte rByte := fun _ _ => rfl

/-- Bytes read one at a time are as many of the first, when there are. -/
theorem rListAux_rByte (n : Nat) (l : List UInt8) :
    rListAux rByte n l = if n ≤ l.length then some (l.take n, l.drop n) else none := by
  induction n generalizing l with
  | zero => simp [rListAux]
  | succ n ih =>
    cases l with
    | nil => simp [rListAux, rByte]
    | cons b
      l =>
      simp only [rListAux, rByte, Option.bind_eq_bind, Option.bind_some, ih, List.length_cons,
        Nat.add_le_add_iff_right, List.take_succ_cons, List.drop_succ_cons]
      split <;> simp

/-- Bytes read in a loop are those a list's reader reads one at a time. -/
theorem rBytes_eq (l : List UInt8) : rBytes l = rList rByte l := by
  simp only [rBytes, rList, Option.all_none, ↓reduceIte, rListAux_rByte]

theorem rt_bytes : RT wBytes rBytes := fun bs rest => (rBytes_eq _).trans (rt_list rt_byte bs rest)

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

theorem rt_client : RT wClient (rClient version) := by
  intro c rest
  simp only [wClient, rClient, List.append_assoc, rt_nat, rt_u32, rt_bool, rt_mode, rt_decoder,
    rt_str, version, Nat.reduceLT, Option.bind_eq_bind, Option.bind_some, List.isEmpty_nil,
    Bool.not_false, Bool.and_self, ↓reduceIte]

theorem rt_held : RT wHeld rHeld := by
  intro kind rest
  cases kind <;> rfl

/-- **The scanner reads back as it was**, within any sequence and outside. -/
theorem rt_scan : RT wScan rScan := by
  intro sc
  induction sc with
  | c1 inner ih =>
    intro rest
    simp only [wScan, List.cons_append, rScan, ih, Option.map_some]
  | _ =>
    intro rest
    simp only [wScan, List.cons_append, List.nil_append, List.append_assoc, rScan, rt_bytes,
      rt_bool, rt_nat, rt_held, Option.map_some, Option.bind_eq_bind, Option.bind_some]

theorem rt_csi : RT wCsi rCsi := by
  intro s rest
  simp only [wCsi, rCsi, List.append_assoc, rt_byte, rt_list (rt_pair rt_nat rt_bool), rt_nat,
    rt_bool, Option.bind_eq_bind, Option.bind_some, Array.toArray_toList]

/-- A parser's state reads back as it was. -/
theorem rt_parser : RT wParser rParser := by
  intro p
  induction p with
  | c1 inner ih =>
    intro rest
    simp only [wParser, List.cons_append, rParser, ih, Option.map_some]
  | _ =>
    intro rest
    simp only [wParser, List.cons_append, List.nil_append, List.append_assoc, rParser, rt_csi,
      rt_bytes, rt_bool, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      Array.toArray_toList]

theorem rt_begun : RT wBegun rBegun := by
  intro b rest
  simp only [wBegun, rBegun, List.append_assoc, rt_parser, rt_nat, Option.bind_eq_bind,
    Option.bind_some]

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

/-- **The terminal of a live session comes back as it was**, within a sequence and outside. -/
theorem rTerminal_wTerminal (vt : Vt.Vt) (live : Vt.LiveReachableVt vt) (rest : List UInt8) :
    rTerminal version (wTerminal vt ++ rest) = some (vt, rest) := by
  unfold rTerminal wTerminal
  rw [List.append_assoc, rt_bytes]
  have back :
    (⟨(Checkpoint.saveBytes { vt, cwd := "", fields := [] }).data.toList.toArray⟩ : ByteArray) =
      Checkpoint.saveBytes { vt, cwd := "", fields := [] } := by
    simp
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [back, loadBytes_saveBytes_live { vt, cwd := "", fields := [] } live]
  simp only [version, Nat.reduceLT, ↓reduceIte, Option.bind_some, rt_begun, Vt.recall_begun live]

/-- Every field of a session but its terminal comes back as it was, beside that terminal. -/
theorem rRest_wRest (s : State) (rest : List UInt8) :
    rRest version s.vt (wRest s ++ rest) = some (s, rest) := by
  have clients := rt_list rt_client
  have observed := rt_opt rt_observation
  unfold version at clients observed
  unfold rRest wRest
  simp only [List.append_assoc, version, rt_scan, clients, rt_fields,
    rt_opt (rt_pair rt_ending rt_bool), rt_bool, rt_nat, rt_opt rt_bytes, rt_opt rt_cmdline,
    rt_opt rt_finished, rt_opt rt_nat, rt_opt rt_progress, observed, rt_saves, Nat.reduceLT,
    ↓reduceIte, Option.bind_eq_bind, Option.bind_some]

/-- The state of a live session comes back as it was, every field. -/
theorem rState_wState (s : State) (live : Vt.LiveReachableVt s.vt) (rest : List UInt8) :
    rState version (wState s ++ rest) = some (s, rest) := by
  unfold rState wState
  rw [List.append_assoc, rTerminal_wTerminal s.vt live]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact rRest_wRest s rest

theorem rt_conn : RT wConn rConn := by
  intro c rest
  simp only [wConn, rConn, List.append_assoc, rt_nat, rt_bytes, rt_opt rt_nat, Option.bind_eq_bind,
    Option.bind_some]

theorem rt_world : RT wWorld (rWorld version) := by
  intro w rest
  simp only [wWorld, rWorld, List.append_assoc, rt_nat, rt_pair rt_nat rt_nat, rt_list rt_nat,
    rt_list rt_conn, rt_bytes, rt_bool, rt_opt rt_nat, version, Nat.reduceLT, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some]

/-- **Carried, not rebuilt.** The handoff of a live session decodes as that session's state and what
its daemon kept for it, every field. -/
theorem decode_encode (s : State) (w : World) (live : Vt.LiveReachableVt s.vt) :
    decode (encode s w) = some (s, w) := by
  have strip :
    stripHeader (header version ++ (wState s ++ wWorld w)) =
      some (version, wState s ++ wWorld w) := by
    simp [stripHeader, header, magic, version, formats_eq]
  have world := rt_world w []
  rw [List.append_nil] at world
  unfold decode encode
  rw [List.append_assoc, strip]
  simp only [Option.bind_eq_bind, Option.bind_some, rState_wState s live, world, List.isEmpty_nil,
    ↓reduceIte]

/-- A read whose every continuation that succeeds yields a state with terminal `vt` yields one
with terminal `vt`. -/
theorem bind_vt {α : Type} {x : Option α} {f : α → Option (State × List UInt8)} {vt : Vt.Vt}
    {s : State} {r : List UInt8} (h : x.bind f = some (s, r))
    (hf : ∀ a s r, f a = some (s, r) → s.vt = vt) : s.vt = vt := by
  cases x with
  | none => simp at h
  | some a => exact hf a s r h

/-- The terminal a handoff holds is one a live session can hold: it goes through the checkpoint
codec, whose terminals are, and holds of a sequence begun only what a terminal holds
(`Vt.recall_live`); and, that forgotten, it is the terminal of the checkpoint it begins with. -/
theorem rTerminal_live {v : Nat} {l rest : List UInt8} {vt : Vt.Vt}
    (h : rTerminal v l = some (vt, rest)) :
    Vt.LiveReachableVt vt ∧
      ∃ blob l',
        rBytes l = some (blob, l') ∧
          (Checkpoint.loadBytes ⟨blob.toArray⟩).map (·.vt) = some vt.quiesce ∧
          (v < 16 → vt.quiesce = vt) := by
  simp only [rTerminal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨blob, l1⟩, hb, c, hc, h⟩ := h
  have accepted := Checkpoint.load_accepted (by rwa [Checkpoint.loadBytes_eq] at hc)
  obtain ⟨begun, recalled, old⟩ : ∃ begun, c.vt.recall begun = some vt ∧ (v < 16 → begun = {}) := by
    split at h
    · obtain ⟨⟨begun, l2⟩, held, h⟩ := Option.bind_eq_some_iff.mp h
      cases held
      obtain ⟨w, recalled, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨{}, recalled, fun _ => rfl⟩
    · rename_i new
      obtain ⟨⟨begun, l2⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, recalled, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨begun, recalled, fun old => absurd old new⟩
  have same : vt.quiesce = c.vt := by rw [Vt.recall_quiesce recalled, accepted.2]
  refine
    ⟨Vt.recall_live accepted.1 recalled, blob, l1, hb, by
      rw [hc, same]; rfl, fun early => ?_⟩
  rw [old early, ← accepted.2] at recalled
  rw [same, Vt.recall_none recalled, accepted.2]

/-- A state read beside a terminal has that terminal. -/
theorem rRest_vt {v : Nat} {vt : Vt.Vt} {l rest : List UInt8} {s : State}
    (h : rRest v vt l = some (s, rest)) : s.vt = vt := by
  unfold rRest at h
  simp only [Option.bind_eq_bind] at h
  repeat'
    (first
      | (refine bind_vt h fun _ _ _ h => ?_)
      | ((try dsimp only at h); split at h))
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]

/-- The state a handoff holds has the terminal its first field holds. -/
theorem rState_vt {v : Nat} {l rest : List UInt8} {s : State} (h : rState v l = some (s, rest)) :
    ∃ l', rTerminal v l = some (s.vt, l') := by
  simp only [rState, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨vt, l'⟩, read, h⟩ := h
  exact ⟨l', by rw [read, rRest_vt h]⟩

/-- **Live by construction**: the terminal of every session a handoff decodes to is one a live
session can hold. -/
theorem decode_live {l : List UInt8} {s : State} {w : World} (h : decode l = some (s, w)) :
    Vt.LiveReachableVt s.vt := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨v, l1⟩, -, ⟨s', l2⟩, hs, ⟨w', l3⟩, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨l', ht⟩ := rState_vt hs
    exact (rTerminal_live ht).1
  · cases h

/-- The scanner check is `Mediation.Scan.Bounded`'s twin. -/
theorem scanFits_iff (sc : Mediation.Scan) : scanFits sc = true ↔ sc.Bounded := by
  induction sc with
  | c1 inner ih => simpa [scanFits, Mediation.Scan.Bounded] using ih
  | _ => simp [scanFits, Mediation.Scan.Bounded]

/-- The bounds check is `Bounded`'s twin. -/
theorem bounded_iff (s : State) : bounded s = true ↔ Bounded s := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, scanFits_iff]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- The connections check is `Held`'s twin. -/
theorem held_iff (s : State) : held s = true ↔ Held s := by
  simp only [held, Held, Ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h c mem => ?_, fun h c mem => ?_⟩
  · have := h c mem
    cases e : c.attached <;> simp_all
  · have := h c mem
    cases e : c.attached <;> simp_all

/-- The paste check is `Wire.pasteCap`'s bound on each record. -/
theorem piecesFit_iff (s : State) :
    piecesFit s = true ↔ ∀ c ∈ s.clients, c.held.utf8ByteSize ≤ Wire.pasteCap := by
  simp only [piecesFit, List.all_eq_true, decide_eq_true_eq]

/-- What `load` takes is what `decode` takes, less the sessions `valid` refuses. -/
theorem load_eq_some {l : List UInt8} {s : State} {w : World} :
    load l = some (s, w) ↔ decode l = some (s, w) ∧ valid s = true := by simp [load]

/-- **A loaded session is one a daemon hands over**: within the bounds every state keeps, unended,
holding its connections as a boot's trace holds them, its terminal one a live session can hold, and
no more of a paste with any connection than a paste's bytes. -/
theorem load_valid {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    Bounded s ∧
      s.ended = none ∧
      Held s ∧ Vt.LiveReachableVt s.vt ∧ ∀ c ∈ s.clients, c.held.utf8ByteSize ≤ Wire.pasteCap := by
  obtain ⟨decoded, ok⟩ := load_eq_some.mp h
  simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨b, e⟩, c⟩, p⟩ := ok
  exact ⟨(bounded_iff s).mp b, e, (held_iff s).mp c, decode_live decoded, (piecesFit_iff s).mp p⟩

/-- A loaded session has not ended. -/
theorem load_unended {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    s.ended = none := (load_valid h).2.1

/-- A loaded session keeps the daemon's composite invariant. -/
theorem load_wf {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) : WF s :=
  ⟨(load_valid h).1, Vt.good_of_liveReachable (load_valid h).2.2.2.1⟩

/-- **Taken whole**: the handoff of a session a daemon hands over loads as that session and what
the daemon kept for it. -/
theorem load_encode (s : State) (w : World) (live : Vt.LiveReachableVt s.vt) (bounded : Bounded s)
    (held : Held s) (unended : s.ended = none)
    (pieces : ∀ c ∈ s.clients, c.held.utf8ByteSize ≤ Wire.pasteCap) :
    load (encode s w) = some (s, w) := by
  refine load_eq_some.mpr ⟨decode_encode s w live, ?_⟩
  simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none]
  exact
    ⟨⟨⟨(bounded_iff s).mpr bounded, unended⟩, (held_iff s).mpr held⟩, (piecesFit_iff s).mpr pieces⟩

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

/-- **`load` takes every handoff a daemon writes.** A state a daemon reaches from a boot whose
terminal a live session can hold, or from a handoff it loaded, that has not ended and holds no more
of a paste with any connection than a paste's bytes hands its session over as itself: its handoff
loads as that state and what the daemon kept for it. -/
theorem reach_load_encode {o : Origin Vt.Vt} {pre : List Event} {s : State}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (reached : reach State.boot load step o pre = some s) (unended : s.ended = none)
    (pieces : ∀ c ∈ s.clients, c.held.utf8ByteSize ≤ Wire.pasteCap) (w : World) :
    load (encode s w) = some (s, w) := by
  obtain ⟨bounded, held, alive⟩ := reach_kept live reached
  exact load_encode s w alive bounded held unended pieces

/-- A daemon saves a handoff exactly when the session has not ended. -/
theorem save_isSome (s : State) (w : World) : (save s w).isSome = s.ended.isNone := by
  unfold save
  cases s.ended.isNone <;> rfl

/-- What a daemon saves is the handoff of its session and what it kept for it, of a session that has
not ended. -/
theorem save_eq_some {s : State} {w : World} {b : List UInt8} (h : save s w = some b) :
    b = encode s w ∧ s.ended = none := by
  unfold save at h
  split at h
  · rename_i unended
    exact ⟨(Option.some.inj h).symm, Option.isNone_iff_eq_none.mp unended⟩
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

/-- **A daemon saves a handoff between any two bytes its program writes**: at the state it reaches
from a boot or a handoff, exactly when no event of the trace ended the session; from a handoff it
refuses, never. -/
theorem saveAt_isSome (o : Origin Vt.Vt) (pre : List Event) (w : World) :
    (saveAt State.boot load step save o pre w).isSome =
      ((reach State.boot load step o pre).isSome && Trace.unended pre) := by
  unfold saveAt reach
  cases started : o.start State.boot load with
  | none => rfl
  | some s0 =>
    simp only [Option.map_some, Option.bind_some, Option.isSome_some]
    rw [save_isSome, trace_ended_isNone, start_unended started]
    simp only [Trace.unended, Option.isNone_none, Bool.true_and]

/-- **A handoff a daemon saves loads back as the very state it saved**: from a boot whose terminal a
live session can hold, or from a handoff, the bytes the state a trace reached saves load as that
state and what the daemon kept for it, when no connection holds more of a paste than a paste's
bytes, as none does (`reach_held_bounded`). -/
theorem saveAt_load {o : Origin Vt.Vt} {pre : List Event} {w : World} {b : List UInt8}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (pieces :
      ∀ s,
        reach State.boot load step o pre = some s →
          ∀ c ∈ s.clients, c.held.utf8ByteSize ≤ Wire.pasteCap)
    (saved : saveAt State.boot load step save o pre w = some b) :
    ∃ s, reach State.boot load step o pre = some s ∧ load b = some (s, w) := by
  unfold saveAt at saved
  obtain ⟨s, reached, saves⟩ := Option.bind_eq_some_iff.mp saved
  obtain ⟨rfl, unended⟩ := save_eq_some saves
  exact ⟨s, reached, reach_load_encode live reached unended (pieces s reached) w⟩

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
  have ended : e.ended = some (.program .unknown, true) := rfl
  have hc : e.client? 1 = some { id := 1 } := rfl
  have loaded : load (encode s w) = some (s, w) :=
    reach_load_encode (o := .boot (Vt.Vt.init 1 1) [] []) (pre := [.connected 1])
      (fun _ _ _ h => by
        cases h; exact .init 1 1)
      rfl rfl
      (fun c mem => by
        change c ∈ [({ id := 1 } : Peer)] at mem
        rw [List.mem_singleton.mp mem]
        simp)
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

/-! ## The handoff as a byte array -/

/-- The bytes a worker packs its session in are the handoff's. -/
theorem encodeB_eq (s : State) (w : World) : (encodeB s w).data.toList = encode s w := by
  simp [encodeB, encode, wState, wTerminal, wBytes, wList, natB_appends, flatMap_wByte]

/-- **A worker packs what a daemon saves**: in a byte array, the same bytes. -/
theorem pack_eq (s : State) (w : World) : (pack s w).map (·.data.toList) = save s w := by
  unfold pack save
  split <;> simp [encodeB_eq]

/-- A header is read in the first five bytes alone. -/
theorem stripHeader_take (l : List UInt8) :
    stripHeader l =
      (stripHeader (l.take 5)).bind fun r =>
        if r.2.isEmpty then some (r.1, l.drop 5) else none := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => rfl
  |
  a ::
      b ::
      c ::
      d ::
      v ::
      rest =>
    simp only [List.take_succ_cons, List.take_zero, stripHeader, List.drop_succ_cons,
      List.drop_zero]
    split <;> simp

/-- A number read at a position ends after it, within the bytes. -/
theorem rNatB_within {b : ByteArray} {i n j : Nat} (h : rNatB b i = some (n, j)) :
    i < j ∧ j ≤ b.size := by
  rw [rNatB_eq] at h
  fun_induction rNatLongB b i generalizing n j with
  | case1 i hi hb =>
    cases h; omega
  | case2 i hi hb hnone ih => cases h
  | case3 i hi hb hi' j' hsome ih =>
    cases h
    have := ih hsome
    omega
  | case4 i hi => cases h

/-- Bytes read at a position are what follows their count there, when as many do. -/
theorem rBytes_drop (b : ByteArray) (i : Nat) :
    rBytes (b.data.toList.drop i) =
      (rNatB b i).bind fun p =>
        if p.2 + p.1 ≤ b.size then
          some ((b.extract p.2 (p.2 + p.1)).data.toList, b.data.toList.drop (p.2 + p.1))
        else none := by
  unfold rBytes
  rw [← rNatB_mirrors b i]
  cases read : rNatB b i with
  | none => rfl
  | some p =>
    obtain ⟨n, j⟩ := p
    have within := (rNatB_within read).2
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, List.length_drop,
      Array.length_toList]
    have size : b.data.size = b.size := rfl
    by_cases fits : j + n ≤ b.size
    · rw [ite_eq_left (by omega), ite_eq_left fits]
      simp [List.take_drop, List.drop_drop]
    · rw [ite_eq_right (by omega), ite_eq_right fits]

/-- What follows a handoff's checkpoint reads as the same session whether each part's reader is
given what the one before left, or all of them are read before the session is judged (`valid`). -/
theorem judged_last (v : Nat) (vt : Vt.Vt) (begun : Vt.Begun) (l : List UInt8) :
    ((vt.recall begun).bind fun vt =>
        (rRest v vt l).bind fun s =>
          (rWorld v s.2).bind fun w =>
            if (w.2.isEmpty && valid s.1) = true then some (s.1, w.1) else none) =
      ((((vt.recall begun).bind fun vt => some (vt, l)).bind fun p => rRest v p.1 p.2).bind fun s =>
            (rWorld v s.2).bind fun w =>
              if w.2.isEmpty = true then some (s.1, w.1) else none).filter
        fun r => valid r.1 := by
  cases vt.recall begun with
  | none => rfl
  | some vt =>
    simp only [Option.bind_some]
    cases rRest v vt l with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      cases rWorld v s.2 with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        cases w.2.isEmpty <;> cases ok : valid s.1 <;> simp [Option.filter, ok]

/-- **A worker unpacks what a new image loads**: of a byte array, what `load` gives of its bytes. -/
theorem unpack_eq (b : ByteArray) : unpack b = load b.data.toList := by
  have head : (b.extract 0 (magic.length + 1)).data.toList = b.data.toList.take 5 := by simp [magic]
  have five : magic.length + 1 = 5 := rfl
  unfold unpack load decode
  rw [stripHeader_take b.data.toList, head, five]
  simp only [Option.bind_eq_bind]
  cases stripHeader (b.data.toList.take 5) with
  | none => rfl
  | some p =>
    obtain ⟨v, l⟩ := p
    simp only [Option.bind_some]
    cases ended : l.isEmpty with
    | false => rfl
    | true =>
      simp only [guard, ↓reduceIte, Option.pure_def, Option.bind_some, rState, rTerminal,
        Option.bind_eq_bind, rBytes_drop]
      cases read : rNatB b 5 with
      | none => rfl
      | some p =>
        obtain ⟨size, i⟩ := p
        simp only [Option.bind_some]
        by_cases fits : i + size ≤ b.size
        · have rest :
            (b.extract (i + size) b.size).data.toList = b.data.toList.drop (i + size) := by
            simp [List.take_of_length_le]
          simp only [fits, ↓reduceIte, Option.bind_some, rest, Array.toArray_toList]
          cases Checkpoint.loadBytes (b.extract i (i + size)) with
          | none => rfl
          | some c =>
            simp only [Option.bind_some]
            by_cases early : v < 16
            · simp only [early, ↓reduceIte]
              exact judged_last v c.vt {} _
            · simp only [early, ↓reduceIte]
              cases rBegun (b.data.toList.drop (i + size)) with
              | none => rfl
              | some p => exact judged_last v c.vt p.1 p.2
        · simp only [fits, ↓reduceIte]
          rfl

/-- The header of a format this version reads strips to that format. -/
theorem stripHeader_header {v : Nat} (hv : v ∈ formats) (rest : List UInt8) :
    stripHeader (header v ++ rest) = some (v, rest) := by
  rw [formats_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    rfl

/-- **A handoff's terminal is the checkpoint it holds first**, but for what it holds of a sequence
begun: of a handoff of a format this version reads that loads, the bytes counted after its header
load as a checkpoint of the loaded session's terminal with its partial parser state forgotten, which
one of a format before 16 holds none of. -/
theorem load_screen {v : Nat} {b rest : List UInt8} {r : State × World} (hv : v ∈ formats)
    (h : load (header v ++ count b.length ++ b ++ rest) = some r) :
    (Checkpoint.loadBytes ⟨b.toArray⟩).map (·.vt) = some r.1.vt.quiesce ∧
      (v < 16 → r.1.vt.quiesce = r.1.vt) := by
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
    obtain ⟨-, blob, l'', hb, screen, old⟩ := rTerminal_live ht
    rw [rt_bytes b rest] at hb
    cases hb
    exact ⟨screen, old⟩
  · cases h

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

/-- A binary answers that it takes a handoff exactly when its own load resumes a session from it. -/
theorem takes_eq (bytes : List UInt8) : takes bytes = (Handoff.load bytes).isSome := rfl

/-- A daemon hands its session over exactly when the probe named the format it writes. -/
theorem proceeds_iff (reported : Option (List Nat)) :
    proceeds reported = true ↔ ∃ formats, reported = some formats ∧ Handoff.version ∈ formats := by
  cases reported <;> simp [proceeds]

/-- **A daemon reads the text a probe printed as the probe gave it**: the UTF-8 of a text spells
that text. -/
theorem answerText_toUTF8 (text : String) : answerText text.toUTF8 = text := by
  have decoded : String.fromUTF8? text.toByteArray = some text := by
    simp only [String.fromUTF8?, text.isValidUTF8, dite_true]
    rfl
  simp [answerText, decoded]

/-- What this binary prints when asked which formats it reads, `Handoff.formats`, separated by
spaces. -/
theorem formatsText_eq : formatsText = "1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17" := by
  rw [← String.toList_inj]
  simp [formatsText, Handoff.formats_eq, Nat.repr_of_lt, Nat.repr_of_ge, toString]

/-- The words of the line this binary prints when asked which formats it reads. -/
theorem formats_words :
    ((formatsText ++ "\n").split Char.isWhitespace).toStringList =
      ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15", "16", "17",
        ""] := by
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

/-- The word `16` reads as its number. -/
theorem sixteen_toNat? : "16".toNat? = some 16 := by
  have spelled : "16" = Nat.repr 16 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 16

/-- The word `17` reads as its number. -/
theorem seventeen_toNat? : "17".toNat? = some 17 := by
  have spelled : "17" = Nat.repr 17 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 17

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
    eleven_toNat?, twelve_toNat?, thirteen_toNat?, fourteen_toNat?, fifteen_toNat?, sixteen_toNat?,
    seventeen_toNat?]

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
