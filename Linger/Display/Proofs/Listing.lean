module

import all Linger.Display.CoreCode.Listing
import all Linger.Display.CoreCode.Status
import Linger.Display.CoreCode.View
import Linger.Display.CoreCode.Title
import Linger.Display.CoreCode.Alert
import all Terminal.Proofs.Render
import all Linger.Display.Proofs.Status
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt.Renderable
import all Linger.Display.Proofs.Columns
public import Linger.Display.CoreSpec

namespace Linger.Display.Listing

theorem rowFields_name (socketName : String) (info : List (String × String)) :
    (rowFields socketName info).lookup "name" = some socketName := by simp [rowFields]

theorem rowFields_reply_excluded (socketName v : String) (info : List (String × String)) :
    (⟨"name", v⟩ : String × String) ∉ (rowFields socketName info).tail := by
  simp [rowFields, List.mem_filter]

theorem rowFields_eq (socketName : String) (info : List (String × String)) :
    rowFields socketName info = ("name", socketName) :: info.filter (·.1 != "name") := rfl

open Linger.Display.Status (Status)

theorem rowStatus_unanswered (info : List (String × String)) (h : answered info = false) :
    (rowStatus (.live info)).state = .unknown := by
  simp [rowStatus, Linger.Display.Status.classify, Linger.Display.Status.stateOf, h]

theorem rowStatus_resumable : rowStatus .stale = ⟨.none, .resumable⟩ := rfl

theorem rowStatus_ended (status : Nat) :
    rowStatus (.ended status) = ⟨.unread, if status = 0 then .exitedOk else .exitedBad⟩ := by
  cases status <;> rfl

theorem rowStatus_recorded (status : Nat) :
    rowStatus (.recorded status) = ⟨.none, if status = 0 then .exitedOk else .exitedBad⟩ := by
  cases status <;> rfl

theorem rowStatus_gone : rowStatus .broken = ⟨.none, .unknown⟩ := rfl

theorem rowStatus_published (progress : Option Terminal.Mediation.Progress)
    (running unseen asks : Bool) (info : List (String × String))
    (hans : info.any (fun kv => (kv.1 == "pid" || kv.1 == "cmd") && kv.2 != "") = true)
    (hexit : info.lookup "exit" = none) (hsaved : info.lookup "saved" = none)
    (hprogress : Status.progressOfName ((info.lookup "progress").getD "") = progress)
    (hrunning : (info.lookup "running" == some "true") = running)
    (hunseen : (info.lookup "unseen" == some "true") = unseen)
    (hasks : (info.lookup "asks" == some "true") = asks) :
    rowStatus (.published progress running unseen asks) = rowStatus (.live info) := by
  simp [rowStatus, answered, flag, hans, hexit, hsaved, hprogress, hrunning, hunseen, hasks]

theorem answered_nil : answered [] = false := rfl

theorem rowStatus_remote_unreadable (attention junk : String)
    (h : Linger.Display.Status.ofName junk = .unknown) :
    (rowStatus (.remote true attention junk)).state = .unknown := by simp [rowStatus, h]

theorem rowStatus_remote_reported (st : Status) :
    rowStatus
        (.remote true (Linger.Display.Status.attentionName st.attention)
          (Linger.Display.Status.name st.state)) =
      st := by
  simp [rowStatus, Linger.Display.Status.ofName_name,
    Linger.Display.Status.ofAttentionName_attentionName]

theorem rowStatus_remote_saved (st : Status) :
    rowStatus
        (.remote false (Linger.Display.Status.attentionName st.attention)
          (Linger.Display.Status.name st.state)) =
      ⟨st.attention,
        if st.state = .exitedOk ∨ st.state = .exitedBad then st.state else .resumable⟩ := by
  obtain ⟨a, s⟩ := st
  cases a <;> cases s <;> rfl

theorem rowStatus_ofRow (row : Row) : rowStatus row = Display.status.ofRow row := by
  cases row with
  | live info => rfl
  | stale => rfl
  | ended status => rfl
  | recorded status => rfl
  | broken => rfl
  | published progress running unseen asks => rfl
  | remote live attention
    peerStatus =>
    simp only [rowStatus, Statuses.ofRow, Display.status]
    split <;> simp_all [or_assoc]

theorem endingText_exit (code : String) : endingText [("exit", code)] = some s!"status {code}" := by
  simp [endingText]

theorem endingText_signal (code signal : String) :
    endingText [("exit", code), ("signal", signal)] = some s!"killed by signal {signal}" := rfl

theorem endingText_unknown (code : String) :
    endingText [("exit", code), ("outcome", "unknown")] = some "outcome unknown" := rfl

theorem flag_absent (info : List (String × String)) (k : String) (h : info.lookup k = none) :
    flag info k = false := by simp [flag, h]

open Terminal.Render (textChar)

theorem bidiControl_textChar (c : Char) :
    Target.Name.bidiControl (textChar c) = Target.Name.bidiControl c := by
  unfold Terminal.Render.textChar Terminal.Render.safeChar
  split
  · rename_i h
    have : Target.Name.bidiControl c = false := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Target.Name.bidiControl, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [this]
    decide
  · split
    · rename_i h
      have : Target.Name.bidiControl c = false := by
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [Target.Name.bidiControl, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      rw [this]
      decide
    · rfl

theorem drawnText_eq (c : Char) :
    drawnText textChar c = if Target.Name.bidiControl c then '\uFFFD' else textChar c := by
  simp only [drawnText, drawnChar, bidiControl_textChar]

theorem drawnText_space : drawnText textChar ' ' = ' ' := by decide

theorem drawnText_safe (c : Char) :
    0x20 ≤ (drawnText textChar c).toNat ∧
      (drawnText textChar c).toNat ≠ 0x7F ∧
      ¬(0x80 ≤ (drawnText textChar c).toNat ∧ (drawnText textChar c).toNat < 0xA0) := by
  rw [drawnText_eq]
  split
  · decide
  · exact Terminal.Render.textChar_safe c

theorem drawnText_bidi (c : Char) : Target.Name.bidiControl (drawnText textChar c) = false := by
  rw [drawnText_eq]
  split
  · decide
  · rename_i h
    rw [bidiControl_textChar]
    simpa using h

theorem same_replacement {c : Char} (hc : c.toNat < 0x300) : Same '\uFFFD' c := by
  have hw : Terminal.Vt.Ref.width c = 1 := by
    unfold Terminal.Vt.Ref.width
    rw [ite_eq_left hc]
  have hr : Terminal.Vt.Ref.regional c = false := by
    unfold Terminal.Vt.Ref.regional
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  refine ⟨?_, ?_, ⟨fun h => absurd h (by decide), fun h => ?_⟩⟩
  · rw [hw]
    decide +kernel
  · rw [hr]
    decide +kernel
  · exfalso
    have hv : ('\uFE0F').toNat = 0xFE0F := by decide
    have := congrArg Char.toNat h
    omega

theorem same_textChar (c : Char) : Same (textChar c) c := by
  unfold Terminal.Render.textChar Terminal.Render.safeChar
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact same_replacement (by omega)
  · split
    · rename_i h
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      exact same_replacement (by omega)
    · exact Same.refl c

theorem same_drawnText (c : Char) : Same (drawnChar (drawnText textChar c)) (drawnChar c) := by
  unfold drawnText
  rw [drawnChar_drawnChar]
  by_cases h : Target.Name.bidiControl c = true
  · have ht : Target.Name.bidiControl (textChar c) = true := by
      rw [bidiControl_textChar]
      exact h
    have e1 : drawnChar (textChar c) = '\uFFFD' := by
      unfold drawnChar
      rw [ite_eq_left ht]
    have e2 : drawnChar c = '\uFFFD' := by
      unfold drawnChar
      rw [ite_eq_left h]
    rw [e1, e2]
    exact Same.refl _
  · have ht : ¬Target.Name.bidiControl (textChar c) = true := by
      rw [bidiControl_textChar]
      exact h
    have e1 : drawnChar (textChar c) = textChar c := by
      unfold drawnChar
      rw [ite_eq_right ht]
    have e2 : drawnChar c = c := by
      unfold drawnChar
      rw [ite_eq_right h]
    rw [e1, e2]
    exact same_textChar c

theorem cols_map_drawnText (cs : List Char) :
    drawnColumns (cs.map (drawnText textChar)) = drawnColumns cs :=
  drawnColumns_map same_drawnText cs

theorem dropTrailingBlanks_prefix (cs : List Char) :
    Terminal.Render.dropTrailingBlanks cs <+: cs := by
  unfold Terminal.Render.dropTrailingBlanks
  have h := List.dropWhile_suffix (l := cs.reverse) (· == ' ')
  have := List.reverse_prefix.mpr (by simpa using h)
  simpa using this

theorem dropTrailingBlanks_blanks (cs : List Char) :
    ∃ blanks : List Char,
      (∀ c ∈ blanks, c = ' ') ∧ cs = Terminal.Render.dropTrailingBlanks cs ++ blanks := by
  refine ⟨(cs.reverse.takeWhile (· == ' ')).reverse, ?_, ?_⟩
  · intro c hc
    have :=
      List.all_eq_true.mp (List.all_takeWhile (p := (· == ' ')) (l := cs.reverse)) c
        (List.mem_reverse.mp hc)
    simpa using this
  · unfold Terminal.Render.dropTrailingBlanks
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

theorem dropTrailingBlanks_length (cs : List Char) :
    (Terminal.Render.dropTrailingBlanks cs).length ≤ cs.length :=
  (dropTrailingBlanks_prefix cs).length_le

theorem cols_cut (room : Nat) (cs : List Char) : drawnColumns (cut room cs) ≤ room := by
  unfold cut
  split
  · assumption
  · split
    · rw [drawnColumns_nil]
      exact Nat.zero_le _
    · rw [drawnColumns_append_opens _ opens_ellipsis, drawnColumns_ellipsis]
      have := drawnColumns_prefix (dropTrailingBlanks_prefix (takeCols (room - 1) cs))
      have := drawnColumns_takeCols (room - 1) cs
      omega

theorem mem_takeCols {room : Nat} {cs : List Char} {c : Char} (h : c ∈ takeCols room cs) :
    c ∈ cs := (takeCols_prefix room cs).subset h

theorem mem_cut {room : Nat} {cs : List Char} {c : Char} (h : c ∈ cut room cs) :
    c ∈ cs ∨ c = '…' := by
  unfold cut at h
  split at h
  · exact .inl h
  · split at h
    · simp at h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (mem_takeCols ((dropTrailingBlanks_prefix _).subset h))
      · exact .inr (by simpa using h)

theorem opens_cut {room : Nat} {cs : List Char} (h : Opens cs) : Opens (cut room cs) := by
  unfold cut
  split
  · exact h
  · split
    · trivial
    · exact
        opens_append (opens_prefix ((dropTrailingBlanks_prefix _).trans (takeCols_prefix _ _)) h)
          opens_ellipsis

theorem after_eq (layout : Layout) (info : List (String × String)) :
    ((columns layout info).drop 2).flatten.drop (look info "name").length =
      (List.replicate (layout.nameCol - cols (look info "name").toList) ' ' ++
            (segments layout (project info)).flatten).map
        (drawnText textChar) := by
  simp only [columns, pad, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    List.flatten_cons, List.map_append, List.append_assoc, ← List.map_flatten]
  rw [List.drop_left' (by simp [String.length])]

open Terminal.Render (utf8s_no_ctl)

theorem humanRow_printable (layout : Layout) (info : List (String × String)) :
    ∀ b ∈ humanRow layout info, 0x20 ≤ b ∧ b ≠ 0x7F := utf8s_no_ctl _

theorem humanRow_no_lf (layout : Layout) (info : List (String × String)) :
    ∀ b ∈ humanRow layout info, b ≠ 0x0A := by
  intro b hb he
  have := (humanRow_printable layout info b hb).1
  rw [he] at this; exact absurd this (by decide)

theorem piecesOf_printable (width : Option Nat) (name attention status : String) (after : List Char)
    (printable : ∀ c ∈ after, 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat)) :
    ∀ piece ∈ piecesOf width name attention status after,
      ∀ c ∈ piece.text, 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat) := by
  intro piece hp c hc
  simp only [piecesOf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hc
    subst c
    cases Status.ofAttentionName attention <;> decide
  · simp only [List.mem_singleton] at hc
    subst c
    decide
  · simp only [List.mem_singleton] at hc
    subst c
    cases Status.ofName status <;> decide
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hc
      have := drawnText_safe raw
      omega
    · have kept : c ∈ after ∨ c = '…' := by
        split at hc
        · rcases mem_cut hc with h | h
          · exact .inl ((dropTrailingBlanks_prefix after).subset h)
          · exact .inr h
        · exact .inl ((dropTrailingBlanks_prefix after).subset hc)
      rcases kept with h | rfl
      · exact printable c h
      · decide

theorem rowPiecesIn_printable (width : Option Nat) (layout : Layout)
    (info : List (String × String)) :
    ∀ piece ∈ rowPiecesIn width layout info,
      ∀ c ∈ piece.text, 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat) := by
  apply piecesOf_printable
  rw [after_eq]
  intro c hc
  obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hc
  have := drawnText_safe raw
  omega

theorem rowPieces_printable (layout : Layout) (info : List (String × String)) :
    ∀ piece ∈ Linger.Display.Listing.rowPieces layout info,
      ∀ c ∈ piece.text, 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat) :=
  rowPiecesIn_printable none layout info

theorem humanRow_text (layout : Layout) (info : List (String × String)) :
    ∃ cs : List Char,
      humanRow layout info = cs.flatMap Terminal.Render.utf8 ∧
        ∀ c ∈ cs, 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0) := by
  refine
    ⟨((rowPieces layout info).flatMap (·.text)).map Terminal.Render.safeChar, by
      unfold humanRow; exact Terminal.Render.utf8s_eq_flatMap _, ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  obtain ⟨piece, hp, hd⟩ := List.mem_flatMap.mp hd
  have h := rowPieces_printable layout info piece hp d hd
  rw [Terminal.Render.safeChar_eq_self ⟨by omega, by omega, by omega⟩]
  omega

theorem rowText_printable (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∀ c ∈ rowText width layout info, Linger.Display.Printable c := by
  intro c hc
  obtain ⟨piece, hp, hc⟩ := List.mem_flatMap.mp hc
  have h := rowPiecesIn_printable width layout info piece hp c hc
  simp only [Linger.Display.Printable]
  omega

theorem piecesOf_bidi (width : Option Nat) (name attention status : String) (after : List Char)
    (free : ∀ c ∈ after, Target.Name.bidiControl c = false) :
    ∀ piece ∈ piecesOf width name attention status after,
      ∀ c ∈ piece.text, Target.Name.bidiControl c = false := by
  intro piece hp c hc
  simp only [piecesOf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hc
    subst c
    cases Status.ofAttentionName attention <;> decide
  · simp only [List.mem_singleton] at hc
    subst c
    decide
  · simp only [List.mem_singleton] at hc
    subst c
    cases Status.ofName status <;> decide
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hc
      exact drawnText_bidi raw
    · have kept : c ∈ after ∨ c = '…' := by
        split at hc
        · rcases mem_cut hc with h | h
          · exact .inl ((dropTrailingBlanks_prefix after).subset h)
          · exact .inr h
        · exact .inl ((dropTrailingBlanks_prefix after).subset hc)
      rcases kept with h | rfl
      · exact free c h
      · decide

theorem rowPiecesIn_bidi (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∀ piece ∈ rowPiecesIn width layout info,
      ∀ c ∈ piece.text, Target.Name.bidiControl c = false := by
  apply piecesOf_bidi
  rw [after_eq]
  intro c hc
  obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hc
  exact drawnText_bidi raw

theorem rowText_drawable (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∀ c ∈ rowText width layout info, Linger.Display.Drawable c := by
  intro c hc
  refine ⟨rowText_printable width layout info c hc, ?_⟩
  obtain ⟨piece, hp, hc⟩ := List.mem_flatMap.mp hc
  exact rowPiecesIn_bidi width layout info piece hp c hc

theorem rowPieces_styles (layout : Layout) (info : List (String × String)) :
    (Linger.Display.Listing.rowPieces layout info).map (·.style) =
      [Status.markStyle (Status.ofAttentionName ((info.lookup "attention").getD "")), none,
        some (Status.style (Status.ofName ((info.lookup "status").getD ""))), none] := rfl

theorem rowPieces_nameSpan (layout : Layout) (info : List (String × String)) :
    (Linger.Display.Listing.rowPieces layout info).map (·.nameSpan) =
      [none, none, none, some (1, ((info.lookup "name").getD "").toList.length)] := rfl

theorem rowPieces_eq (layout : Layout) (info : List (String × String)) :
    ∃ text,
      Linger.Display.Listing.rowPieces layout info =
        [{ text := [Status.mark (Status.ofAttentionName ((info.lookup "attention").getD ""))],
           style := Status.markStyle (Status.ofAttentionName ((info.lookup "attention").getD "")) },
          { text := [' '] },
          { text := [Status.icon (Status.ofName ((info.lookup "status").getD ""))],
            style := some (Status.style (Status.ofName ((info.lookup "status").getD ""))) },
          { text, nameSpan := some (1, ((info.lookup "name").getD "").toList.length) }] := ⟨_, rfl⟩

theorem rowPiecesIn_eq (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∃ text,
      Linger.Display.Listing.rowPiecesIn width layout info =
        [{ text := [Status.mark (Status.ofAttentionName ((info.lookup "attention").getD ""))],
           style := Status.markStyle (Status.ofAttentionName ((info.lookup "attention").getD "")) },
          { text := [' '] },
          { text := [Status.icon (Status.ofName ((info.lookup "status").getD ""))],
            style := some (Status.style (Status.ofName ((info.lookup "status").getD ""))) },
          { text, nameSpan := some (1, ((info.lookup "name").getD "").toList.length) }] := ⟨_, rfl⟩

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr' fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem project_congr {info info' : List (String × String)}
    (h : ∀ key ∈ sources, info.lookup key = info'.lookup key) : project info = project info' := by
  unfold project only
  exact filterMap_congr' fun key hk => by rw [h key hk]

theorem only_congr {keys : List String} {info info' : List (String × String)}
    (h : ∀ key ∈ keys, info.lookup key = info'.lookup key) : only keys info = only keys info' := by
  unfold only
  exact filterMap_congr' fun key hk => by rw [h key hk]

theorem cells_sources (i : Nat) (info info' : List (String × String))
    (h : ∀ key ∈ cellSources.getD i [], info.lookup key = info'.lookup key) :
    (cells info)[i]? = (cells info')[i]? := by
  match i, h with
  | 0, h =>
    unfold cells; rw [only_congr h]; rfl
  | 1, h =>
    unfold cells; rw [only_congr h]; rfl
  | 2, h =>
    unfold cells; rw [only_congr h]; rfl
  | 3, h =>
    unfold cells; rw [only_congr h]; rfl
  | 4, h =>
    unfold cells; rw [only_congr h]; rfl
  | 5, h =>
    unfold cells; rw [only_congr h]; rfl
  | n + 6, _ => simp [cells]

theorem lookup_only_not_mem {key : String} (info : List (String × String)) :
    ∀ {keys : List String}, key ∉ keys → (only keys info).lookup key = none
  | [], _ => rfl
  | k :: ks, h => by
    have hk : (key == k) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun e => h (e ▸ List.mem_cons_self)
    have rest := lookup_only_not_mem info (keys := ks) fun m => h (List.mem_cons_of_mem k m)
    unfold only at rest ⊢
    rw [List.filterMap_cons]
    cases info.lookup k with
    | none => exact rest
    | some v => simp only [Option.map_some, List.lookup_cons, hk, rest]

theorem lookup_only_mem {key : String} (info : List (String × String)) :
    ∀ {keys : List String}, key ∈ keys → (only keys info).lookup key = info.lookup key
  | [], h => absurd h List.not_mem_nil
  | k :: ks, h => by
    by_cases e : key = k
    · subst e
      by_cases m : key ∈ ks
      · have rest := lookup_only_mem info m
        unfold only at rest ⊢
        rw [List.filterMap_cons]
        cases hl : info.lookup key with
        | none =>
          simp only [Option.map_none]; rw [rest, hl]
        | some v => simp
      · have rest := lookup_only_not_mem info m
        unfold only at rest ⊢
        rw [List.filterMap_cons]
        cases hl : info.lookup key with
        | none =>
          simp only [Option.map_none]; exact rest
        | some v => simp
    · have m : key ∈ ks := (List.mem_cons.mp h).resolve_left e
      have hk : (key == k) = false := by simpa using e
      have rest := lookup_only_mem info m
      unfold only at rest ⊢
      rw [List.filterMap_cons]
      cases info.lookup k with
      | none =>
        simp only [Option.map_none]; exact rest
      | some v => simp only [Option.map_some, List.lookup_cons, hk, rest]

theorem only_project {keys : List String} (h : ∀ key ∈ keys, key ∈ sources)
    (info : List (String × String)) : only keys (project info) = only keys info :=
  only_congr fun key hk => lookup_only_mem info (h key hk)

theorem cells_project (info : List (String × String)) : cells (project info) = cells info := by
  have s0 : ∀ key ∈ cellSources.getD 0 [], key ∈ sources := by decide
  have s1 : ∀ key ∈ cellSources.getD 1 [], key ∈ sources := by decide
  have s2 : ∀ key ∈ cellSources.getD 2 [], key ∈ sources := by decide
  have s3 : ∀ key ∈ cellSources.getD 3 [], key ∈ sources := by decide
  have s4 : ∀ key ∈ cellSources.getD 4 [], key ∈ sources := by decide
  have s5 : ∀ key ∈ cellSources.getD 5 [], key ∈ sources := by decide
  unfold cells
  rw [only_project s0, only_project s1, only_project s2, only_project s3, only_project s4,
    only_project s5]

theorem layoutOf_eq (rows : List (List (String × String))) (capped : Bool) :
    layoutOf rows capped = Layout.of cells rows capped := by
  simp only [layoutOf, Layout.of, cells_project]
  rfl

theorem rowText_sources (width : Option Nat) (layout : Layout) (info info' : List (String × String))
    (h : ∀ key ∈ sources, info.lookup key = info'.lookup key) :
    rowText width layout info = rowText width layout info' := by
  have hn : look info "name" = look info' "name" := by
    simp only [look, h "name" (by simp [sources])]
  have hs : look info "status" = look info' "status" := by
    simp only [look, h "status" (by simp [sources])]
  have ha : look info "attention" = look info' "attention" := by
    simp only [look, h "attention" (by simp [sources])]
  have hc : columns layout info = columns layout info' := by
    unfold columns
    rw [hn, hs, ha, project_congr h]
  simp only [rowText, rowPiecesIn, hn, hs, ha, hc]

theorem caption_precedence (info : List (String × String)) :
    ((info.lookup "title").getD "" ≠ "" → caption info = (info.lookup "title").getD "") ∧
      ((info.lookup "title").getD "" = "" →
        (info.lookup "status_text").getD "" ≠ "" →
        caption info = (info.lookup "status_text").getD "") ∧
      ((info.lookup "title").getD "" = "" →
        (info.lookup "status_text").getD "" = "" →
        caption info = (info.lookup "description").getD "") ∧
      (program info = "" ∨ ¬(command (program info)).toList <:+: (caption info).toList) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, ?_⟩
  · simp [caption, look, String.isEmpty_iff, h]
  · simp [caption, look, String.isEmpty_iff, h, h']
  · simp [caption, look, String.isEmpty_iff, h, h']
  · unfold program
    split
    · exact .inl rfl
    · rename_i hn
      exact .inr (by simpa using hn)

theorem rowText_head (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    Status.mark (Status.ofAttentionName ((info.lookup "attention").getD "")) ::
        ' ' ::
        Status.icon (Status.ofName ((info.lookup "status").getD "")) ::
        ' ' :: ((info.lookup "name").getD "").toList.map (drawnText Terminal.Render.textChar) <+:
      rowText width layout info := by
  simp only [rowText, rowPiecesIn, piecesOf, look, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, List.map_cons, drawnText_space]
  exact ⟨_, rfl⟩

theorem icon_one (st : Status.State) :
    Terminal.Vt.Ref.width (drawnChar (Status.icon st)) = 1 ∧
      Terminal.Vt.Ref.regional (drawnChar (Status.icon st)) = false := by
  cases st <;> decide +kernel

theorem mark_one (a : Status.Attention) :
    Terminal.Vt.Ref.width (drawnChar (Status.mark a)) = 1 ∧
      Terminal.Vt.Ref.regional (drawnChar (Status.mark a)) = false := by
  cases a <;> decide +kernel

theorem segments_opens (layout : Layout) (rest : List (String × String)) :
    ∀ l ∈ segments layout rest, Opens l := by
  intro l hl
  unfold segments at hl
  obtain ⟨⟨w, i⟩, _, rfl⟩ := List.mem_map.mp hl
  show Opens (if w = 0 then [] else ' ' :: pad w (cut w ((cells rest).getD i "").toList) ++ [' '])
  split
  · trivial
  · exact opens_append (opens_space _) (opens_space _)

theorem after_opens (layout : Layout) (info : List (String × String)) :
    Opens (((columns layout info).drop 2).flatten.drop (look info "name").length) := by
  rw [after_eq]
  exact
    opens_map same_drawnText
      (opens_append (opens_replicate _) (opens_flatten (segments_opens layout (project info))))

theorem piecesOf_width (width : Nat) (name attention status : String) {after : List Char}
    (h : Opens after) :
    drawnColumns ((piecesOf (some width) name attention status after).flatMap (·.text)) ≤
      max width (4 + drawnColumns name.toList) := by
  have hm := mark_one (Status.ofAttentionName attention)
  have hi := icon_one (Status.ofName status)
  simp only [piecesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.map_cons, drawnText_space]
  rw [drawnColumns_cons_one hm.1 hm.2, drawnColumns_space, drawnColumns_cons_one hi.1 hi.2,
    drawnColumns_space,
    drawnColumns_append_opens _ (opens_cut (opens_prefix (dropTrailingBlanks_prefix after) h)),
    cols_map_drawnText]
  have hc : cols name.toList = drawnColumns name.toList := rfl
  have := cols_cut (width - 4 - cols name.toList) (Terminal.Render.dropTrailingBlanks after)
  omega

theorem rowText_width (width : Nat) (layout : Layout) (info : List (String × String)) :
    drawnColumns (rowText (some width) layout info) ≤
      max width (4 + drawnColumns ((info.lookup "name").getD "").toList) :=
  piecesOf_width width _ _ _ (after_opens layout info)

theorem segments_cols (layout : Layout) (rest : List (String × String)) :
    ((segments layout rest).map (·.map (drawnText textChar))).map drawnColumns =
      layout.widths.map fun w => if w = 0 then 0 else w + 2 := by
  have e :=
    congrArg (List.map fun w => if w = 0 then 0 else w + 2) (List.zipIdx_map_fst 0 layout.widths)
  rw [List.map_map] at e
  rw [← e]
  unfold segments
  simp only [List.map_map]
  apply List.map_congr_left
  intro ⟨w, i⟩ _
  by_cases hw : w = 0
  · simp only [Function.comp, hw, ↓reduceIte, List.map_nil, drawnColumns_nil]
  · simp only [Function.comp, hw, ↓reduceIte]
    rw [cols_map_drawnText, drawnColumns_append_space, drawnColumns_space, drawnColumns_nil]
    unfold pad
    rw [drawnColumns_append_blanks]
    have hc :
      cols (cut w ((cells rest).getD i "").toList) =
        drawnColumns (cut w ((cells rest).getD i "").toList) :=
      rfl
    have := cols_cut w ((cells rest).getD i "").toList
    omega

theorem columns_spans (layout : Layout) (info : List (String × String))
    (hname : drawnColumns ((info.lookup "name").getD "").toList ≤ layout.nameCol) (k : Nat) :
    drawnColumns ((columns layout info).take k).flatten = (layout.spans.take k).sum := by
  have hm := mark_one (Status.ofAttentionName (look info "attention"))
  have hi := icon_one (Status.ofName (look info "status"))
  have hp :
    drawnColumns ((pad layout.nameCol (look info "name").toList).map (drawnText textChar)) =
      layout.nameCol := by
    rw [cols_map_drawnText]
    unfold pad
    rw [drawnColumns_append_blanks]
    have hc : cols (look info "name").toList = drawnColumns ((info.lookup "name").getD "").toList :=
      rfl
    have hl :
      drawnColumns (look info "name").toList = drawnColumns ((info.lookup "name").getD "").toList :=
      rfl
    omega
  have hseg : ∀ l ∈ (segments layout (project info)).map (·.map (drawnText textChar)), Opens l := by
    intro l hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    exact opens_map same_drawnText (segments_opens layout (project info) s hs)
  match k with
  | 0 => rfl
  |
  1 =>
    simp only [columns, Layout.spans, List.cons_append, List.nil_append, List.take_succ_cons,
      List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.sum_cons,
      List.sum_nil]
    rw [drawnColumns_cons_one hm.1 hm.2, drawnColumns_space, drawnColumns_nil]
    omega
  |
  2 =>
    simp only [columns, Layout.spans, List.cons_append, List.nil_append, List.take_succ_cons,
      List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.sum_cons,
      List.sum_nil]
    rw [drawnColumns_cons_one hm.1 hm.2, drawnColumns_space, drawnColumns_cons_one hi.1 hi.2,
      drawnColumns_space, drawnColumns_nil]
    omega
  |
  j +
      3 =>
    have ht :
      ∀ l ∈ ((segments layout (project info)).map (·.map (drawnText textChar))).take j, Opens l :=
      fun l hl => hseg l (List.mem_of_mem_take hl)
    simp only [columns, Layout.spans, List.cons_append, List.nil_append, List.take_succ_cons,
      List.flatten_cons, List.sum_cons]
    rw [drawnColumns_cons_one hm.1 hm.2, drawnColumns_space, drawnColumns_cons_one hi.1 hi.2,
      drawnColumns_space, drawnColumns_append_opens _ (opens_flatten ht), hp,
      drawnColumns_flatten ht, List.map_take, segments_cols]
    omega

theorem columns_aligned (layout : Layout) (info : List (String × String)) :
    (∃ blanks : List Char,
        (∀ c ∈ blanks, c = ' ') ∧
          (columns layout info).flatten = rowText none layout info ++ blanks) ∧
      (drawnColumns ((info.lookup "name").getD "").toList ≤ layout.nameCol →
        ∀ k, drawnColumns ((columns layout info).take k).flatten = (layout.spans.take k).sum) := by
  constructor
  · obtain ⟨blanks, hb, hsplit⟩ :=
      dropTrailingBlanks_blanks
        (((columns layout info).drop 2).flatten.drop (look info "name").length)
    refine ⟨blanks, hb, ?_⟩
    have htc := drawnText_space
    have hname :
      ((columns layout info).drop 2).flatten.take (look info "name").length =
        (look info "name").toList.map (drawnText textChar) := by
      simp only [columns, pad, List.cons_append, List.nil_append, List.drop_succ_cons,
        List.drop_zero, List.flatten_cons, List.map_append, List.append_assoc]
      rw [List.take_left' (by simp [String.length])]
    have whole :
      (columns layout info).flatten =
        Status.mark (Status.ofAttentionName (look info "attention")) ::
          ' ' ::
          Status.icon (Status.ofName (look info "status")) ::
          ' ' :: ((columns layout info).drop 2).flatten := by
      simp [columns]
    rw [whole, ←
      List.take_append_drop (look info "name").length ((columns layout info).drop 2).flatten, hname,
      hsplit]
    simp [rowText, rowPiecesIn, piecesOf, htc]
  · exact columns_spans layout info

theorem Paint.keep_none (p : Paint) : p.keep none = none := by cases p <;> rfl

theorem renderPieces_plain (pieces : List RowPiece) :
    Linger.Display.Listing.renderPieces .plain pieces =
      Terminal.Render.utf8s (pieces.flatMap (·.text)) := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
    simp_all [renderPieces, Paint.keep, Terminal.Render.utf8s, List.flatMap_append]

theorem terminalListing_plain (width : Option Nat) (rows : List (List (String × String))) :
    Linger.Display.Listing.terminalListing .plain width rows =
      if rows.isEmpty then Terminal.Render.utf8s "no sessions".toList ++ [0x0A]
      else
        rows.flatMap
          (fun r =>
            Terminal.Render.utf8s (rowText width (layoutOf rows width.isSome) r) ++ [0x0A]) := by
  simp [terminalListing]

theorem terminalListing_plain_printable (width : Option Nat)
    (rows : List (List (String × String))) :
    ∀ b ∈ terminalListing .plain width rows, (0x20 ≤ b ∧ b ≠ 0x7F) ∨ b = 0x0A := by
  intro b hb
  rw [terminalListing_plain] at hb
  by_cases hz : rows.isEmpty
  · rw [ite_eq_left hz] at hb
    rcases List.mem_append.mp hb with h | h
    · exact Or.inl (utf8s_no_ctl _ b h)
    · exact Or.inr (by simpa using h)
  · rw [ite_eq_right hz] at hb
    rw [List.mem_flatMap] at hb
    obtain ⟨r, -, hbr⟩ := hb
    rcases List.mem_append.mp hbr with h | h
    · exact Or.inl (utf8s_no_ctl _ b h)
    · exact Or.inr (by simpa using h)

theorem cut_eq_clip (room : Nat) (cs : List Char) : cut room cs = clip room cs := by
  simp only [cut, clip, cols, takeCols_eq_fit, Terminal.Render.dropTrailingBlanks]

theorem rowText_within (w : Nat) (layout : Layout) (info : List (String × String)) :
    rowText (some w) layout info =
      (rowText none layout info).take (4 + ((info.lookup "name").getD "").length) ++
        clip (w - 4 - drawnColumns ((info.lookup "name").getD "").toList)
          ((rowText none layout info).drop (4 + ((info.lookup "name").getD "").length)) := by
  simp only [rowText, rowPiecesIn, piecesOf, look, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  generalize Terminal.Render.dropTrailingBlanks _ = tail
  have long :
    ([Status.mark (Status.ofAttentionName ((info.lookup "attention").getD ""))] ++
          ([' '] ++
            ([Status.icon (Status.ofName ((info.lookup "status").getD ""))] ++
              List.map (drawnText Terminal.Render.textChar)
                (' ' :: ((info.lookup "name").getD "").toList)))).length =
      4 + ((info.lookup "name").getD "").length := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      String.length_toList]
    omega
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  rw [← List.append_assoc, ← List.append_assoc] at long
  rw [List.take_left' long, List.drop_left' long, cut_eq_clip]
  rfl

theorem rowText_columns (layout : Layout) (info : List (String × String)) :
    rowText none layout info =
      (columns layout info).flatten.take (4 + ((info.lookup "name").getD "").length) ++
        (((columns layout info).flatten.drop
                (4 + ((info.lookup "name").getD "").length)).reverse.dropWhile
            (· == ' ')).reverse := by
  have htc := drawnText_space
  have hname :
    ((columns layout info).drop 2).flatten.take (look info "name").length =
      (look info "name").toList.map (drawnText textChar) := by
    simp only [columns, pad, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.flatten_cons, List.map_append, List.append_assoc]
    rw [List.take_left' (by simp [String.length])]
  have whole :
    (columns layout info).flatten =
      [Status.mark (Status.ofAttentionName (look info "attention")), ' ',
          Status.icon (Status.ofName (look info "status")), ' '] ++
        ((look info "name").toList.map (drawnText textChar) ++
          ((columns layout info).drop 2).flatten.drop (look info "name").length) := by
    rw [← hname, List.take_append_drop]
    simp [columns]
  have long :
    ([Status.mark (Status.ofAttentionName (look info "attention")), ' ',
            Status.icon (Status.ofName (look info "status")), ' '] ++
          (look info "name").toList.map (drawnText textChar)).length =
      4 + ((info.lookup "name").getD "").length := by
    simp only [look, List.length_append, List.length_cons, List.length_nil, List.length_map,
      String.length_toList]
  rw [whole, ← List.append_assoc, List.take_left' long, List.drop_left' long]
  simp [rowText, rowPiecesIn, piecesOf, htc, Terminal.Render.dropTrailingBlanks, look]

theorem columns_cells (layout : Layout) (info : List (String × String)) :
    (columns layout info).drop 3 =
      layout.widths.zipIdx.map fun wi =>
        (if wi.1 = 0 then []
            else ' ' :: padTo wi.1 (clip wi.1 ((cells info).getD wi.2 "").toList) ++ [' ']).map
          (drawnText Terminal.Render.textChar) := by
  simp only [columns, segments, cells_project, List.map_map, List.cons_append, List.nil_append,
    List.drop_succ_cons, List.drop_zero]
  apply List.map_congr_left
  intro wi _
  simp only [Function.comp, cut_eq_clip]
  rfl

end Linger.Display.Listing

namespace Linger.Display

@[simp]
theorem listing_rowFields : listing.rowFields = Listing.rowFields := rfl

@[simp]
theorem listing_rowStatus : listing.rowStatus = Listing.rowStatus := rfl

@[simp]
theorem listing_terminalListing : listing.terminalListing = Listing.terminalListing := rfl

@[simp]
theorem listing_rowText : listing.rowText = Listing.rowText := rfl

@[simp]
theorem listing_columns : listing.columns = Listing.columns := rfl

@[simp]
theorem listing_cells : listing.cells = Listing.cells := rfl

@[simp]
theorem listing_caption : listing.caption = Listing.caption := rfl

@[simp]
theorem listing_program : listing.program = Listing.program := rfl

@[simp]
theorem listing_porcelain : listing.porcelain = Listing.porcelain := rfl

@[simp]
theorem listing_sort {α : Type} :
    (listing.sort : (α → Status.Status) → List α → List α) = View.sort := rfl

@[simp]
theorem listing_before : listing.before = View.before := rfl

@[simp]
theorem listing_hidden : listing.hidden = View.hidden := rfl

@[simp]
theorem listing_compose : listing.compose = Title.compose := rfl

@[simp]
theorem listing_attention : listing.attention = Title.attention := rfl

@[simp]
theorem listing_announce : listing.announce = Alert.announce := rfl

@[simp]
theorem listing_notification : listing.notification = Alert.notification := rfl

@[simp]
theorem listing_held : listing.held = Alert.held := rfl

end Linger.Display
