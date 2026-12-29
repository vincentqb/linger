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

namespace Linger.Session.Handoff

open Terminal
open Linger.Session.Checkpoint

theorem formats_eq : formats = [17] := rfl

theorem rt_byte : RT wByte rByte := fun _ _ => rfl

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

theorem rt_client : RT wClient rClient := by
  intro c rest
  simp only [wClient, rClient, List.append_assoc, rt_nat, rt_u32, rt_bool, rt_mode, rt_decoder,
    rt_str, Option.bind_eq_bind, Option.bind_some, List.isEmpty_nil, Bool.not_false, Bool.and_self,
    ↓reduceIte]

theorem rt_held : RT wHeld rHeld := by
  intro kind rest
  cases kind <;> rfl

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

theorem rt_said : RT wSaid rSaid := by
  intro said rest
  cases said with
  | none => rfl
  | some progress => cases progress <;> rfl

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

theorem rt_observation : RT wObservation rObservation := by
  intro o rest
  simp only [wObservation, rObservation, List.append_assoc, rt_nat, rt_bool, rt_opt rt_foreground,
    rt_opt rt_bool, Option.bind_eq_bind, Option.bind_some]

theorem rt_fields : RT wFields rFields := fun kvs rest => rt_list (rt_pair rt_str rt_str) kvs rest

theorem rt_saves : RT wSaves rSaves := by
  intro v rest
  simp only [wSaves, rSaves, List.append_assoc, rt_bool, rt_opt rt_nat, Option.bind_eq_bind,
    Option.bind_some]

theorem rTerminal_wTerminal (vt : Vt.Vt) (live : Vt.LiveReachableVt vt) (rest : List UInt8) :
    rTerminal (wTerminal vt ++ rest) = some (vt, rest) := by
  unfold rTerminal wTerminal
  rw [List.append_assoc, rt_bytes]
  have back :
    (⟨(Checkpoint.saveBytes { vt, cwd := "", fields := [] }).data.toList.toArray⟩ : ByteArray) =
      Checkpoint.saveBytes { vt, cwd := "", fields := [] } := by
    simp
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [back, loadBytes_saveBytes_live { vt, cwd := "", fields := [] } live]
  simp only [Option.bind_some, rt_begun, Vt.recall_begun live]

theorem rRest_wRest (s : State) (rest : List UInt8) :
    rRest s.vt (wRest s ++ rest) = some (s, rest) := by
  unfold rRest wRest
  simp only [List.append_assoc, rt_scan, rt_list rt_client, rt_fields,
    rt_opt (rt_pair rt_ending rt_bool), rt_bool, rt_nat, rt_opt rt_bytes, rt_opt rt_cmdline,
    rt_opt rt_finished, rt_opt rt_nat, rt_opt rt_said, rt_opt rt_observation, rt_saves,
    Option.bind_eq_bind, Option.bind_some]

theorem rState_wState (s : State) (live : Vt.LiveReachableVt s.vt) (rest : List UInt8) :
    rState (wState s ++ rest) = some (s, rest) := by
  unfold rState wState
  rw [List.append_assoc, rTerminal_wTerminal s.vt live]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact rRest_wRest s rest

theorem rt_conn : RT wConn rConn := by
  intro c rest
  simp only [wConn, rConn, List.append_assoc, rt_nat, rt_bytes, rt_opt rt_nat, Option.bind_eq_bind,
    Option.bind_some]

theorem rt_world : RT wWorld rWorld := by
  intro w rest
  simp only [wWorld, rWorld, List.append_assoc, rt_nat, rt_pair rt_nat rt_nat, rt_list rt_nat,
    rt_list rt_conn, rt_bytes, rt_bool, Option.bind_eq_bind, Option.bind_some]

theorem stripHeader_header (rest : List UInt8) : stripHeader (header version ++ rest) = some rest :=
  rfl

theorem decode_encode (s : State) (w : World) (live : Vt.LiveReachableVt s.vt) :
    decode (encode s w) = some (s, w) := by
  have world := rt_world w []
  rw [List.append_nil] at world
  unfold decode encode
  rw [List.append_assoc, stripHeader_header]
  simp only [Option.bind_eq_bind, Option.bind_some, rState_wState s live, world, List.isEmpty_nil,
    ↓reduceIte]

theorem rTerminal_live {l rest : List UInt8} {vt : Vt.Vt} (h : rTerminal l = some (vt, rest)) :
    Vt.LiveReachableVt vt ∧
      ∃ blob l',
        rBytes l = some (blob, l') ∧
          (Checkpoint.loadBytes ⟨blob.toArray⟩).map (·.vt) = some vt.quiesce := by
  simp only [rTerminal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨blob, l1⟩, hb, c, hc, ⟨begun, l2⟩, -, w, recalled, h⟩ := h
  cases h
  have accepted := Checkpoint.load_accepted (by rwa [Checkpoint.loadBytes_eq] at hc)
  refine ⟨Vt.recall_live accepted.1 recalled, blob, l1, hb, ?_⟩
  rw [hc, Vt.recall_quiesce recalled, accepted.2]
  rfl

theorem rRest_vt {vt : Vt.Vt} {l rest : List UInt8} {s : State} (h : rRest vt l = some (s, rest)) :
    s.vt = vt := by
  unfold rRest at h
  simp only [Option.bind_eq_bind] at h
  repeat obtain ⟨⟨_, _⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]

theorem rState_vt {l rest : List UInt8} {s : State} (h : rState l = some (s, rest)) :
    ∃ l', rTerminal l = some (s.vt, l') := by
  simp only [rState, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨vt, l'⟩, read, h⟩ := h
  exact ⟨l', by rw [read, rRest_vt h]⟩

theorem decode_live {l : List UInt8} {s : State} {w : World} (h : decode l = some (s, w)) :
    Vt.LiveReachableVt s.vt := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l1, -, ⟨s', l2⟩, hs, ⟨w', l3⟩, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨l', ht⟩ := rState_vt hs
    exact (rTerminal_live ht).1
  · cases h

theorem scanFits_iff (sc : Mediation.Scan) : scanFits sc = true ↔ sc.Bounded := by
  induction sc with
  | c1 inner ih => simpa [scanFits, Mediation.Scan.Bounded] using ih
  | _ => simp [scanFits, Mediation.Scan.Bounded]

theorem bounded_iff (s : State) : bounded s = true ↔ Bounded s := by
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, scanFits_iff]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem held_iff (s : State) : held s = true ↔ Held s := by
  simp only [held, Held, Ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun h c mem => ?_, fun h c mem => ?_⟩
  · have := h c mem
    cases e : c.attached <;> simp_all
  · have := h c mem
    cases e : c.attached <;> simp_all

theorem load_eq_some {l : List UInt8} {s : State} {w : World} :
    load l = some (s, w) ↔ decode l = some (s, w) ∧ valid s = true := by simp [load]

theorem load_valid {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    Bounded s ∧ s.ended = none ∧ Held s ∧ Vt.LiveReachableVt s.vt := by
  obtain ⟨decoded, ok⟩ := load_eq_some.mp h
  simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨b, e⟩, c⟩ := ok
  exact ⟨(bounded_iff s).mp b, e, (held_iff s).mp c, decode_live decoded⟩

theorem load_unended {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) :
    s.ended = none := (load_valid h).2.1

theorem load_wf {l : List UInt8} {s : State} {w : World} (h : load l = some (s, w)) : WF s :=
  ⟨(load_valid h).1, Vt.good_of_liveReachable (load_valid h).2.2.2⟩

theorem load_encode (s : State) (w : World) (live : Vt.LiveReachableVt s.vt) (bounded : Bounded s)
    (held : Held s) (unended : s.ended = none) : load (encode s w) = some (s, w) := by
  refine load_eq_some.mpr ⟨decode_encode s w live, ?_⟩
  simp only [valid, Bool.and_eq_true, Option.isNone_iff_eq_none]
  exact ⟨⟨(bounded_iff s).mpr bounded, unended⟩, (held_iff s).mpr held⟩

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
    exact ⟨(load_valid loaded).1, (load_valid loaded).2.2.1, (load_valid loaded).2.2.2⟩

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

theorem reach_load_encode {o : Origin Vt.Vt} {pre : List Event} {s : State}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (reached : reach State.boot load step o pre = some s) (unended : s.ended = none) (w : World) :
    load (encode s w) = some (s, w) := by
  obtain ⟨bounded, held, alive⟩ := reach_kept live reached
  exact load_encode s w alive bounded held unended

theorem save_isSome (s : State) (w : World) : (save s w).isSome = s.ended.isNone := by
  unfold save
  cases s.ended.isNone <;> rfl

theorem save_eq_some {s : State} {w : World} {b : List UInt8} (h : save s w = some b) :
    b = encode s w ∧ s.ended = none := by
  unfold save at h
  split at h
  · rename_i unended
    exact ⟨(Option.some.inj h).symm, Option.isNone_iff_eq_none.mp unended⟩
  · cases h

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

theorem saveAt_load {o : Origin Vt.Vt} {pre : List Event} {w : World} {b : List UInt8}
    (live : ∀ vt fields metadata, o = .boot vt fields metadata → Vt.LiveReachableVt vt)
    (saved : saveAt State.boot load step save o pre w = some b) :
    ∃ s, reach State.boot load step o pre = some s ∧ load b = some (s, w) := by
  unfold saveAt at saved
  obtain ⟨s, reached, saves⟩ := Option.bind_eq_some_iff.mp saved
  obtain ⟨rfl, unended⟩ := save_eq_some saves
  exact ⟨s, reached, reach_load_encode live reached unended w⟩

def someWorld : World :=
  { listenFd := 0, ptyFd := 0, childPid := 0, signals := (0, 0), locks := [], conns := [],
    ptyIn := [], login := false, asker := 0 }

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
      rfl rfl w
  refine ⟨s, w, loaded, ?_⟩
  show (step e (.msg 1 .wait)).2.any (·.tells) = true
  rw [step_msg_some hc]
  unfold onMsg
  simp [ended, Ending.told, Effect.tells]

theorem encode_header (s : State) (w : World) :
    (encode s w).take (header version).length = header version := by simp [encode]

theorem save_headed (s : State) (w : World) : (save s w).all (headed version) = true := by
  unfold save
  split <;> simp [headed, encode_header]

theorem decode_unknown (v : Nat) (rest : List UInt8) (unknown : v ∉ formats) (small : v < 256) :
    decode (header v ++ rest) = none := by
  have other : ¬UInt8.ofNat version = UInt8.ofNat v := fun same =>
    unknown
      (List.mem_singleton.mpr
        (by simpa [version, Nat.mod_eq_of_lt small] using (congrArg UInt8.toNat same).symm))
  have strip : stripHeader (header v ++ rest) = none := by
    simp [stripHeader, header, magic, List.isPrefixOf?, other]
  simp [decode, strip]

theorem load_unknown (v : Nat) (rest : List UInt8) (unknown : v ∉ formats) (small : v < 256) :
    load (header v ++ rest) = none := by simp [load, decode_unknown v rest unknown small]

theorem fds_kept (w : World) : ∀ fd ∈ w.fds, fd ∈ kept w := fun _ h => by
  simpa [kept, World.fds] using h

theorem flatMap_wByte (b : List UInt8) : b.flatMap wByte = b := by
  induction b with
  | nil => rfl
  | cons x b ih => simp [List.flatMap_cons, wByte, ih]

theorem count_eq_wNat (n : Nat) : count n = wNat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [count, wNat]
    by_cases h : n < 128
    · simp [h]
    · simp only [h, ↓reduceDIte]
      rw [ih (n / 128) (Nat.div_lt_self (by omega) (by omega))]

theorem encodeB_eq (s : State) (w : World) : (encodeB s w).data.toList = encode s w := by
  simp [encodeB, encode, wState, wTerminal, wBytes, wList, natB_appends, flatMap_wByte]

theorem pack_eq (s : State) (w : World) : (pack s w).map (·.data.toList) = save s w := by
  unfold pack save
  split <;> simp [encodeB_eq]

theorem stripHeader_take (l : List UInt8) :
    stripHeader l =
      (stripHeader (l.take 5)).bind fun r => if r.isEmpty then some (l.drop 5) else none := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
    simp [stripHeader, header, magic, List.isPrefixOf?]
  |
  a ::
      b ::
      c ::
      d ::
      v ::
      rest =>
    simp only [stripHeader, header, magic, List.cons_append, List.nil_append, List.isPrefixOf?,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    repeat' split
    all_goals simp_all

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

theorem judged_last (vt : Vt.Vt) (begun : Vt.Begun) (l : List UInt8) :
    ((vt.recall begun).bind fun vt =>
        (rRest vt l).bind fun s =>
          (rWorld s.2).bind fun w =>
            if (w.2.isEmpty && valid s.1) = true then some (s.1, w.1) else none) =
      ((((vt.recall begun).bind fun vt => some (vt, l)).bind fun p => rRest p.1 p.2).bind fun s =>
            (rWorld s.2).bind fun w => if w.2.isEmpty = true then some (s.1, w.1) else none).filter
        fun r => valid r.1 := by
  cases vt.recall begun with
  | none => rfl
  | some vt =>
    simp only [Option.bind_some]
    cases rRest vt l with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      cases rWorld s.2 with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        cases w.2.isEmpty <;> cases ok : valid s.1 <;> simp [Option.filter, ok]

theorem unpack_eq (b : ByteArray) : unpack b = load b.data.toList := by
  have head : (b.extract 0 (magic.length + 1)).data.toList = b.data.toList.take 5 := by simp [magic]
  have five : magic.length + 1 = 5 := rfl
  unfold unpack load decode
  rw [stripHeader_take b.data.toList, head, five]
  simp only [Option.bind_eq_bind]
  cases stripHeader (b.data.toList.take 5) with
  | none => rfl
  | some l =>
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
            cases rBegun (b.data.toList.drop (i + size)) with
            | none => rfl
            | some p => exact judged_last c.vt p.1 p.2
        · simp only [fits, ↓reduceIte]
          rfl

theorem load_screen {v : Nat} {b rest : List UInt8} {r : State × World} (hv : v ∈ formats)
    (h : load (header v ++ count b.length ++ b ++ rest) = some r) :
    (Checkpoint.loadBytes ⟨b.toArray⟩).map (·.vt) = some r.1.vt.quiesce := by
  obtain ⟨s, w⟩ := r
  obtain rfl : v = version := List.mem_singleton.mp hv
  obtain ⟨h, -⟩ := load_eq_some.1 h
  have bytes : count b.length ++ (b ++ rest) = wBytes b ++ rest := by
    rw [count_eq_wNat, wBytes, wList, flatMap_wByte, List.append_assoc]
  rw [List.append_assoc, List.append_assoc, bytes] at h
  simp only [decode, stripHeader_header, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at h
  obtain ⟨⟨s', l2⟩, hs, ⟨w', l3⟩, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨l', ht⟩ := rState_vt hs
    obtain ⟨-, blob, l'', hb, screen⟩ := rTerminal_live ht
    rw [rt_bytes b rest] at hb
    cases hb
    exact screen
  · cases h

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

theorem proceeds_iff (reported : Option (List Nat)) :
    proceeds reported = true ↔ ∃ formats, reported = some formats ∧ Handoff.version ∈ formats := by
  cases reported <;> simp [proceeds]

theorem answerText_toUTF8 (text : String) : answerText text.toUTF8 = text := by
  have decoded : String.fromUTF8? text.toByteArray = some text := by
    simp only [String.fromUTF8?, text.isValidUTF8, dite_true]
    rfl
  simp [answerText, decoded]

theorem formatsText_eq : formatsText = "17" := by
  rw [← String.toList_inj]
  simp [formatsText, Handoff.formats_eq, toString, Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]

theorem formats_words :
    ((formatsText ++ "\n").split Char.isWhitespace).toStringList = ["17", ""] := by
  rw [formatsText_eq]
  simp [String.toList_split_bool, List.splitOnP_cons_eq_ite_splitOnPPrepend,
    List.splitOnPPrepend_cons_eq_ite]

theorem seventeen_toNat? : "17".toNat? = some 17 := by
  have spelled : "17" = Nat.repr 17 := by
    rw [← String.toList_inj]
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  rw [spelled]
  exact Nat.toNat?_repr 17

theorem readFormats_formatsText :
    readFormats (formatsText ++ "\n").toUTF8 = some Handoff.formats := by
  simp only [readFormats]
  rw [answerText_toUTF8, formats_words]
  simp [Handoff.formats_eq, seventeen_toNat?]

theorem gather_eq_some (held chunk out : ByteArray) :
    gather held chunk = some out ↔ held.size + chunk.size ≤ answerCap ∧ held ++ chunk = out := by
  unfold gather
  split <;> rename_i fits <;> simp [fits]

theorem gather_size (held chunk out : ByteArray) (h : gather held chunk = some out) :
    out.size ≤ answerCap := by
  obtain ⟨fits, rfl⟩ := (gather_eq_some held chunk out).1 h
  simpa [ByteArray.size_append] using fits

theorem room_add (held : ByteArray) (h : held.size ≤ answerCap) :
    held.size + room held = answerCap + 1 := by
  unfold room
  omega

end Linger.Session.Upgrade
