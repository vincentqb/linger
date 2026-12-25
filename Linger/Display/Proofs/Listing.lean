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

/-! # A list row's identity is its socket filename, not the reply

The `info` reply is data from another process (a local
daemon, or — via porcelain — a remote host's `linger`), so it is not
trusted to name itself. `rowFields` derives the row's `name` from the
socket filename alone; these two theorems say the reply can neither
change it (`rowFields_name`) nor smuggle a second one in
(`rowFields_reply_excluded`).
-/

namespace Linger.Display.Listing

/-- The row's `name` is the socket filename for ANY reply, so a peer's
reply can never spoof another session's identity. -/
theorem rowFields_name (socketName : String) (info : List (String × String)) :
    (rowFields socketName info).lookup "name" = some socketName := by simp [rowFields]

/-- Nothing after the leading name — everything the reply contributed —
carries the "name" key: the reply's own name (if any) is physically
dropped, not merely shadowed. -/
theorem rowFields_reply_excluded (socketName v : String) (info : List (String × String)) :
    (⟨"name", v⟩ : String × String) ∉ (rowFields socketName info).tail := by
  simp [rowFields, List.mem_filter]

/-- **A row's fields are its name and its answer's**: its socket's name, under `name`, and then
every field of its session's answer but a `name`, in order. -/
theorem rowFields_eq (socketName : String) (info : List (String × String)) :
    rowFields socketName info = ("name", socketName) :: info.filter (·.1 != "name") := rfl

/-! ## Row identity extends to the status column

Row identity says a reply cannot rename a row. These say it
cannot lie about the row's *health* either: where a row came from, a socket, an end record or
a peer, comes from the caller as its `Row`, never from the reply.
-/

open Linger.Display.Status (Status)

/-- A live socket that did not answer is `unknown`, whatever the reply
contained — so a daemon too busy to answer cannot be reported as idle, and a
crafted reply cannot claim otherwise. -/
theorem rowStatus_unanswered (info : List (String × String)) (h : answered info = false) :
    (rowStatus (.live info)).state = .unknown := by
  simp [rowStatus, Linger.Display.Status.classify, Linger.Display.Status.stateOf, h]

/-- No socket, but a checkpoint whose end record does not say how its program ended, is
`resumable`, whatever the reply contained (there is no daemon to have sent one). -/
theorem rowStatus_resumable : rowStatus .stale = ⟨.none, .resumable⟩ := rfl

/-- **An ended session is a result nobody saw**: a saved row whose end record says its program
ended shows `✓` for status 0 and `✗` for any other, with news, `∙`, since a checkpoint is kept for
an ending only while nobody was attached, until the first attach shows it or `kill` discards
it. -/
theorem rowStatus_ended (status : Nat) :
    rowStatus (.ended status) = ⟨.unread, if status = 0 then .exitedOk else .exitedBad⟩ := by
  cases status <;> rfl

/-- **An ending with no session left to look at has no news**: a name with no socket and no
checkpoint, whose end record says how its program ended, shows `✓` for status 0 and `✗` for any
other, with nothing unread, since no session is left to look at and an attach would start a new
one. -/
theorem rowStatus_recorded (status : Nat) :
    rowStatus (.recorded status) = ⟨.none, if status = 0 then .exitedOk else .exitedBad⟩ := by
  cases status <;> rfl

/-- No socket and an unreadable saved session is `unknown`. -/
theorem rowStatus_gone : rowStatus .broken = ⟨.none, .unknown⟩ := rfl

/-- **A summary that reads records shows what asking would**: a row read from the name's end
record has the status of any answer from its daemon that reports the same `progress`, `running`,
`unseen` and `asks` and no ending, nor a save a signal to it made, from a daemon that reports
`running`, as every daemon whose `unseen` means unread lines does. -/
theorem rowStatus_published (progress : Option Terminal.Mediation.Progress)
    (running unseen asks : Bool) (info : List (String × String))
    (hans : info.any (fun kv => (kv.1 == "pid" || kv.1 == "cmd") && kv.2 != "") = true)
    (hexit : info.lookup "exit" = none) (hsaved : info.lookup "saved" = none)
    (hprogress : Status.progressOfName ((info.lookup "progress").getD "") = progress)
    (hcurrent : (info.lookup "running").isSome = true)
    (hrunning : (info.lookup "running" == some "true") = running)
    (hunseen : (info.lookup "unseen" == some "true") = unseen)
    (hasks : (info.lookup "asks" == some "true") = asks) :
    rowStatus (.published progress running unseen asks) = rowStatus (.live info) := by
  simp [rowStatus, answered, flag, hans, hexit, hsaved, hprogress, hcurrent, hrunning, hunseen,
    hasks]

/-- An empty reply is not an answer, so a busy daemon lists as `unknown`
rather than as a healthy idle session. This is row identity applied to
health: the row still carries its real name, and is honestly marked as one we
could not read. -/
theorem answered_nil : answered [] = false := rfl

/-- A peer cannot claim a state we could not read: an absent or unrecognised
`status` reports `unknown`, not `idle`. This is what keeps a remote glyph an
honest statement rather than an inference from liveness alone. -/
theorem rowStatus_remote_unreadable (attention junk : String)
    (h : Linger.Display.Status.ofName junk = .unknown) :
    (rowStatus (.remote true attention junk)).state = .unknown := by simp [rowStatus, h]

/-- …and a peer that does report one is taken at its word, since it is the
authority on its own session. Round-trips through the porcelain names by
`ofName_name` and `ofAttentionName_attentionName`. -/
theorem rowStatus_remote_reported (st : Status) :
    rowStatus
        (.remote true (Linger.Display.Status.attentionName st.attention)
          (Linger.Display.Status.name st.state)) =
      st := by
  simp [rowStatus, Linger.Display.Status.ofName_name,
    Linger.Display.Status.ofAttentionName_attentionName]

/-- A session a peer lists as saved shows its peer's attention and how its program ended, `✓` or
`✗`, as the peer says; any other state a peer reports for it, it shows as resumable, since only a
running session can be working, idle or in error. -/
theorem rowStatus_remote_saved (st : Status) :
    rowStatus
        (.remote false (Linger.Display.Status.attentionName st.attention)
          (Linger.Display.Status.name st.state)) =
      ⟨st.attention,
        if st.state = .exitedOk ∨ st.state = .exitedBad then st.state else .resumable⟩ := by
  obtain ⟨a, s⟩ := st
  cases a <;> cases s <;> rfl

/-- **A row's status is the one linger's statuses give it**, by where the row came from, as
`Display.Statuses.ofRow` reads it of `Display.status`. -/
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

/-- An ended row says how its program ended in the words a client prints when a session ends:
the status of an exit, -/
theorem endingText_exit (code : String) : endingText [("exit", code)] = some s!"status {code}" := by
  simp [endingText]

/-- …the signal that killed it, -/
theorem endingText_signal (code signal : String) :
    endingText [("exit", code), ("signal", signal)] = some s!"killed by signal {signal}" := rfl

/-- …or that linger did not see how it ended, as `Session.outcomeFields` writes each. A row
without these fields, as from a peer, says only that it ended. -/
theorem endingText_unknown (code : String) :
    endingText [("exit", code), ("outcome", "unknown")] = some "outcome unknown" := rfl

/-- A missing or malformed flag reads as `false`, so an omission cannot make
a row look busier or fresher than it is. -/
theorem flag_absent (info : List (String × String)) (k : String) (h : info.lookup k = none) :
    flag info k = false := by simp [flag, h]

/-! ## The width rule

Widths are the columns the terminal's reference takes as it types a text after a blank
(`Linger.Display.drawnColumns`): a glyph's marks take none, a VS16 makes a glyph of one column
two and two regional indicators make one flag, each character as linger draws it. -/

open Terminal.Render (textChar)

/-- Making a character printable keeps whether it is a bidirectional control: what it replaces is
a control, which is none, and its replacement is none. -/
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

/-- A character a listing draws is the replacement character for a bidirectional control, and the
printable character otherwise. -/
theorem drawnText_eq (c : Char) :
    drawnText textChar c = if Target.Name.bidiControl c then '\uFFFD' else textChar c := by
  simp only [drawnText, drawnChar, bidiControl_textChar]

/-- A listing draws a blank as a blank. -/
theorem drawnText_space : drawnText textChar ' ' = ' ' := by decide

/-- A character a listing draws is printable. -/
theorem drawnText_safe (c : Char) :
    0x20 ≤ (drawnText textChar c).toNat ∧
      (drawnText textChar c).toNat ≠ 0x7F ∧
      ¬(0x80 ≤ (drawnText textChar c).toNat ∧ (drawnText textChar c).toNat < 0xA0) := by
  rw [drawnText_eq]
  split
  · decide
  · exact Terminal.Render.textChar_safe c

/-- A character a listing draws is no bidirectional control. -/
theorem drawnText_bidi (c : Char) : Target.Name.bidiControl (drawnText textChar c) = false := by
  rw [drawnText_eq]
  split
  · decide
  · rename_i h
    rw [bidiControl_textChar]
    simpa using h

/-- The replacement character is typed as any character below U+0300 is: one column wide, no
regional indicator and no VS16. -/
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

/-- Making a character printable types it alike: what it replaces is below U+00A0, as U+FFFD is
typed. -/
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

/-- A character a listing draws is drawn as the character itself is typed: a bidirectional
control as U+FFFD, and any other character as its printable one, which is typed alike it. -/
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

/-- A text a listing draws takes the columns the text takes. -/
theorem cols_map_drawnText (cs : List Char) :
    drawnColumns (cs.map (drawnText textChar)) = drawnColumns cs :=
  drawnColumns_map same_drawnText cs

/-- Dropping trailing blanks keeps a start of the text. -/
theorem dropTrailingBlanks_prefix (cs : List Char) :
    Terminal.Render.dropTrailingBlanks cs <+: cs := by
  unfold Terminal.Render.dropTrailingBlanks
  have h := List.dropWhile_suffix (l := cs.reverse) (· == ' ')
  have := List.reverse_prefix.mpr (by simpa using h)
  simpa using this

/-- What dropping trailing blanks drops is blanks. -/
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

/-- A cut fits its room. -/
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

/-- What `takeCols` keeps is of its text. -/
theorem mem_takeCols {room : Nat} {cs : List Char} {c : Char} (h : c ∈ takeCols room cs) :
    c ∈ cs := (takeCols_prefix room cs).subset h

/-- A cut keeps characters of its text, and adds at most an ellipsis. -/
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

/-- A cut of a text that joins no glyph before it joins none: it keeps a start of the text, or
ends it with an ellipsis. -/
theorem opens_cut {room : Nat} {cs : List Char} (h : Opens cs) : Opens (cut room cs) := by
  unfold cut
  split
  · exact h
  · split
    · trivial
    · exact
        opens_append (opens_prefix ((dropTrailingBlanks_prefix _).trans (takeCols_prefix _ _)) h)
          opens_ellipsis

/-- What a row shows after its name, before blanks are dropped: the name's padding and the cells,
each in its column, drawn as a listing draws them. -/
theorem after_eq (layout : Layout) (info : List (String × String)) :
    ((columns layout info).drop 2).flatten.drop (look info "name").length =
      (List.replicate (layout.nameCol - cols (look info "name").toList) ' ' ++
            (segments layout (project info)).flatten).map
        (drawnText textChar) := by
  simp only [columns, pad, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    List.flatten_cons, List.map_append, List.append_assoc, ← List.map_flatten]
  rw [List.drop_left' (by simp [String.length])]

/-! ## The human-readable listing is safe to print

The listing goes straight to a terminal, so a control byte in any displayed value — a `cmd`, a
label, a checkpoint filename, a `-r` host — would run as an escape sequence. These say it
cannot, for ANY `info` a reply could carry: the row is rendered through `Render.utf8s`, which
maps every C0/DEL codepoint to U+FFFD, so the guarantee needs no hypothesis about the source.
The `infoText` argument (`Session.infoText_framing`), applied one layer out at the display. -/

open Terminal.Render (utf8s_no_ctl)

/-- **Every byte of a printed row is printable content** — no C0 control, no DEL — whatever the
reply contained. `humanRow` ends in `utf8s`, so this is `utf8s`'s own guarantee. -/
theorem humanRow_printable (layout : Layout) (info : List (String × String)) :
    ∀ b ∈ humanRow layout info, 0x20 ≤ b ∧ b ≠ 0x7F := utf8s_no_ctl _

/-- A row carries no newline, so a `cmd` or label value cannot forge a listing row. -/
theorem humanRow_no_lf (layout : Layout) (info : List (String × String)) :
    ∀ b ∈ humanRow layout info, b ≠ 0x0A := by
  intro b hb he
  have := (humanRow_printable layout info b hb).1
  rw [he] at this; exact absurd this (by decide)

/-- Pieces remove controls before width calculation or styling. A terminal
renderer therefore never clips inside an untrusted escape sequence. -/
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

/-- A row of any width is printable piece by piece. -/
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

/-- The row a listing and the picker share is printable piece by piece. -/
theorem rowPieces_printable (layout : Layout) (info : List (String × String)) :
    ∀ piece ∈ Linger.Display.Listing.rowPieces layout info,
      ∀ c ∈ piece.text, 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat) :=
  rowPiecesIn_printable none layout info

/-- **A printed row, character by character**: the UTF-8 encoding of codepoints that are no
C0 control, DEL or C1 control. `humanRow_printable` is the byte-level half, which an encoded
C1 control satisfies. -/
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

/-- **Every field of a row is clean text**: each character a row of any width shows is
printable, whatever the record holds. -/
theorem rowText_printable (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∀ c ∈ rowText width layout info, Linger.Display.Printable c := by
  intro c hc
  obtain ⟨piece, hp, hc⟩ := List.mem_flatMap.mp hc
  have h := rowPiecesIn_printable width layout info piece hp c hc
  simp only [Linger.Display.Printable]
  omega

/-- A row's pieces hold no bidirectional control when what they show after the name holds none:
the badges, the blank and the name, drawn, hold none. -/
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

/-- A row of any width holds no bidirectional control, piece by piece. -/
theorem rowPiecesIn_bidi (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∀ piece ∈ rowPiecesIn width layout info,
      ∀ c ∈ piece.text, Target.Name.bidiControl c = false := by
  apply piecesOf_bidi
  rw [after_eq]
  intro c hc
  obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hc
  exact drawnText_bidi raw

/-- **Every field of a row is drawn as written**: each character a row of any width shows is
printable and no bidirectional control, whatever the record holds. -/
theorem rowText_drawable (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∀ c ∈ rowText width layout info, Linger.Display.Drawable c := by
  intro c hc
  refine ⟨rowText_printable width layout info c hc, ?_⟩
  obtain ⟨piece, hp, hc⟩ := List.mem_flatMap.mp hc
  exact rowPiecesIn_bidi width layout info piece hp c hc

/-- Exactly the badges are styled; the space between them, the name, details, labels and
watchers are plain. -/
theorem rowPieces_styles (layout : Layout) (info : List (String × String)) :
    (Linger.Display.Listing.rowPieces layout info).map (·.style) =
      [Status.markStyle (Status.ofAttentionName ((info.lookup "attention").getD "")), none,
        some (Status.style (Status.ofName ((info.lookup "status").getD ""))), none] := rfl

/-- Query emphasis addresses only the name after the body's leading space.
Its length comes from the actual name, independently of padding or metadata. -/
theorem rowPieces_nameSpan (layout : Layout) (info : List (String × String)) :
    (Linger.Display.Listing.rowPieces layout info).map (·.nameSpan) =
      [none, none, none, some (1, ((info.lookup "name").getD "").toList.length)] := rfl

/-- A row's four pieces: the styled mark, a space, the styled glyph, then the text whose name span
is the name's. -/
theorem rowPieces_eq (layout : Layout) (info : List (String × String)) :
    ∃ text,
      Linger.Display.Listing.rowPieces layout info =
        [{ text := [Status.mark (Status.ofAttentionName ((info.lookup "attention").getD ""))],
           style := Status.markStyle (Status.ofAttentionName ((info.lookup "attention").getD "")) },
          { text := [' '] },
          { text := [Status.icon (Status.ofName ((info.lookup "status").getD ""))],
            style := some (Status.style (Status.ofName ((info.lookup "status").getD ""))) },
          { text, nameSpan := some (1, ((info.lookup "name").getD "").toList.length) }] := ⟨_, rfl⟩

/-- A row's four pieces within any width: the styled mark, a space, the styled glyph, then the
text whose name span is the name's. -/
theorem rowPiecesIn_eq (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    ∃ text,
      Linger.Display.Listing.rowPiecesIn width layout info =
        [{ text := [Status.mark (Status.ofAttentionName ((info.lookup "attention").getD ""))],
           style := Status.markStyle (Status.ofAttentionName ((info.lookup "attention").getD "")) },
          { text := [' '] },
          { text := [Status.icon (Status.ofName ((info.lookup "status").getD ""))],
            style := some (Status.style (Status.ofName ((info.lookup "status").getD ""))) },
          { text, nameSpan := some (1, ((info.lookup "name").getD "").toList.length) }] := ⟨_, rfl⟩

/-! ## Each field from its one source -/

/-- `filterMap` reads its function only on the list's elements. -/
theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr' fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- Two records that agree on the `sources` fields project to the same record. -/
theorem project_congr {info info' : List (String × String)}
    (h : ∀ key ∈ sources, info.lookup key = info'.lookup key) : project info = project info' := by
  unfold project only
  exact filterMap_congr' fun key hk => by rw [h key hk]

/-- Two records that agree on `keys` keep the same fields of them. -/
theorem only_congr {keys : List String} {info info' : List (String × String)}
    (h : ∀ key ∈ keys, info.lookup key = info'.lookup key) : only keys info = only keys info' := by
  unfold only
  exact filterMap_congr' fun key hk => by rw [h key hk]

/-- **Each cell reads only its own fields**: two records that agree on a cell's fields
(`cellSources`) show the same text in that cell, whatever their other fields say. -/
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
  | n + 5, _ => simp [cells]

/-- The fields of `keys` hold no field of a key outside them. -/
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

/-- The fields of `keys` hold a record's field of each of them. -/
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

/-- A record's projection keeps the fields of any keys among its sources. -/
theorem only_project {keys : List String} (h : ∀ key ∈ keys, key ∈ sources)
    (info : List (String × String)) : only keys (project info) = only keys info :=
  only_congr fun key hk => lookup_only_mem info (h key hk)

/-- A record's projection shows the cells the record does. -/
theorem cells_project (info : List (String × String)) : cells (project info) = cells info := by
  have s0 : ∀ key ∈ cellSources.getD 0 [], key ∈ sources := by decide
  have s1 : ∀ key ∈ cellSources.getD 1 [], key ∈ sources := by decide
  have s2 : ∀ key ∈ cellSources.getD 2 [], key ∈ sources := by decide
  have s3 : ∀ key ∈ cellSources.getD 3 [], key ∈ sources := by decide
  have s4 : ∀ key ∈ cellSources.getD 4 [], key ∈ sources := by decide
  unfold cells
  rw [only_project s0, only_project s1, only_project s2, only_project s3, only_project s4]

/-- **The layout is the view's**: `layoutOf` lays out rows as `Layout.of` does, by the columns
linger draws text in and the rows' cells. -/
theorem layoutOf_eq (rows : List (List (String × String))) (capped : Bool) :
    layoutOf rows capped = Layout.of cells rows capped := by
  simp only [layoutOf, Layout.of, cells_project]
  rfl

/-- **Each displayed field comes from its one source**: a row reads only the `sources` fields,
so no other field of a reply, and no label but the description, changes what it shows. -/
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

/-- **The program's words over linger's over the operating system's**: a nonempty title is the
caption; without one, the program's status text is; without either, a description an older linger
saved is; and the foreground program shows only when the caption does not already name it. -/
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

/-- **The width rule never cuts the glyphs or the name**: every row, of any width, starts with
its attention's mark, a space, its state's glyph, a space and its whole name. -/
theorem rowText_head (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    Status.mark (Status.ofAttentionName ((info.lookup "attention").getD "")) ::
        ' ' ::
        Status.icon (Status.ofName ((info.lookup "status").getD "")) ::
        ' ' :: ((info.lookup "name").getD "").toList.map (drawnText Terminal.Render.textChar) <+:
      rowText width layout info := by
  simp only [rowText, rowPiecesIn, piecesOf, look, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, List.map_cons, drawnText_space]
  exact ⟨_, rfl⟩

/-- A state's glyph is drawn as a character of one column that is no regional indicator. -/
theorem icon_one (st : Status.State) :
    Terminal.Vt.Ref.width (drawnChar (Status.icon st)) = 1 ∧
      Terminal.Vt.Ref.regional (drawnChar (Status.icon st)) = false := by
  cases st <;> decide +kernel

/-- An attention's mark is drawn as a character of one column that is no regional indicator. -/
theorem mark_one (a : Status.Attention) :
    Terminal.Vt.Ref.width (drawnChar (Status.mark a)) = 1 ∧
      Terminal.Vt.Ref.regional (drawnChar (Status.mark a)) = false := by
  cases a <;> decide +kernel

/-- Each part of a row after its name opens with a blank or is empty. -/
theorem segments_opens (layout : Layout) (rest : List (String × String)) :
    ∀ l ∈ segments layout rest, Opens l := by
  intro l hl
  unfold segments at hl
  obtain ⟨⟨w, i⟩, _, rfl⟩ := List.mem_map.mp hl
  show Opens (if w = 0 then [] else ' ' :: pad w (cut w ((cells rest).getD i "").toList) ++ [' '])
  split
  · trivial
  · exact opens_append (opens_space _) (opens_space _)

/-- What a row shows after its name joins no glyph before it: it is blanks and parts that each
open with a blank, or nothing. -/
theorem after_opens (layout : Layout) (info : List (String × String)) :
    Opens (((columns layout info).drop 2).flatten.drop (look info "name").length) := by
  rw [after_eq]
  exact
    opens_map same_drawnText
      (opens_append (opens_replicate _) (opens_flatten (segments_opens layout (project info))))

/-- Pieces within a width take no more columns than it, unless their glyphs and name alone do,
when what follows the name joins no glyph before it. -/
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

/-- **…and fits the rest within the width**: a row given a width takes no more columns than it,
unless its glyph and name alone do. -/
theorem rowText_width (width : Nat) (layout : Layout) (info : List (String × String)) :
    drawnColumns (rowText (some width) layout info) ≤
      max width (4 + drawnColumns ((info.lookup "name").getD "").toList) :=
  piecesOf_width width _ _ _ (after_opens layout info)

/-! ## One field, one column -/

/-- Each part of a row after its name takes its column's width and a blank on each side, or
nothing for a column of width zero. -/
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

/-- While a row's name fits its column, each start of the row's parts takes the columns of the
spans of as many parts. -/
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

/-- **Each field starts at its column's offset**: a row's parts are its text and then blanks, and,
while its name fits the name column, each start of its parts takes the columns of the spans its
layout gives as many parts, so each field starts at the same column in every row of a view. -/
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

/-- No paint keeps a style that is not there. -/
theorem Paint.keep_none (p : Paint) : p.keep none = none := by cases p <;> rfl

/-- Painted plain, row pieces are exactly the bytes of their text. -/
theorem renderPieces_plain (pieces : List RowPiece) :
    Linger.Display.Listing.renderPieces .plain pieces =
      Terminal.Render.utf8s (pieces.flatMap (·.text)) := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
    simp_all [renderPieces, Paint.keep, Terminal.Render.utf8s, List.flatMap_append]

/-- Plain terminal output is exactly the plain rows: one row per session over the shared name
column, within the width when one is given, each LF-terminated, or the empty-state line. -/
theorem terminalListing_plain (width : Option Nat) (rows : List (List (String × String))) :
    Linger.Display.Listing.terminalListing .plain width rows =
      if rows.isEmpty then Terminal.Render.utf8s "no sessions".toList ++ [0x0A]
      else
        rows.flatMap
          (fun r =>
            Terminal.Render.utf8s (rowText width (layoutOf rows width.isSome) r) ++ [0x0A]) := by
  simp [terminalListing]

/-- **Every byte of the whole plain listing is printable content or a row-terminating
newline** — the only bytes are what the rows render and the `0x0A` separators. -/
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

/-! ## Each part as the specification states it -/

/-- `cut` is the specification's `clip`. -/
theorem cut_eq_clip (room : Nat) (cs : List Char) : cut room cs = clip room cs := by
  simp only [cut, clip, cols, takeCols_eq_fit, Terminal.Render.dropTrailingBlanks]

/-- **A row's text within a width is the one the specification states**: its text, its four
columns before its name and the name whole, then what follows them cut to the room the width
leaves (`clip`). -/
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

/-- **A row's text is its columns, without the blanks at their end**: its four columns before its
name and the name as they are, then what follows them without its trailing blanks. -/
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

/-- **The columns after a row's name are the ones the specification states**: each cell cut to
its column's width and padded to it (`clip`, `padTo`), between two blanks, each character as a
listing shows it, and nothing for a column of width zero. -/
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

/-! ## linger's listings

Each field of linger's listings, `Linger.Display.listing`, is the function of its name, by which
simp reads the bundle. -/

namespace Linger.Display

/-- linger's listings give a row's fields as `Listing.rowFields` does. -/
@[simp]
theorem listing_rowFields : listing.rowFields = Listing.rowFields := rfl

/-- linger's listings show a row's status as `Listing.rowStatus` does. -/
@[simp]
theorem listing_rowStatus : listing.rowStatus = Listing.rowStatus := rfl

/-- linger's listings print a terminal listing as `Listing.terminalListing` does. -/
@[simp]
theorem listing_terminalListing : listing.terminalListing = Listing.terminalListing := rfl

/-- linger's listings lay out a row's text as `Listing.rowText` does. -/
@[simp]
theorem listing_rowText : listing.rowText = Listing.rowText := rfl

/-- linger's listings lay out a row's columns as `Listing.columns` does. -/
@[simp]
theorem listing_columns : listing.columns = Listing.columns := rfl

/-- linger's listings give a row's cells as `Listing.cells` does. -/
@[simp]
theorem listing_cells : listing.cells = Listing.cells := rfl

/-- linger's listings give a row's caption as `Listing.caption` does. -/
@[simp]
theorem listing_caption : listing.caption = Listing.caption := rfl

/-- linger's listings give a row's program as `Listing.program` does. -/
@[simp]
theorem listing_program : listing.program = Listing.program := rfl

/-- linger's listings print porcelain as `Listing.porcelain` does. -/
@[simp]
theorem listing_porcelain : listing.porcelain = Listing.porcelain := rfl

/-- linger's listings order rows as `View.sort` does. -/
@[simp]
theorem listing_sort {α : Type} :
    (listing.sort : (α → Status.Status) → List α → List α) = View.sort := rfl

/-- linger's listings order names as `View.before` does. -/
@[simp]
theorem listing_before : listing.before = View.before := rfl

/-- linger's listings count what a chooser leaves out as `View.hidden` does. -/
@[simp]
theorem listing_hidden : listing.hidden = View.hidden := rfl

/-- linger's listings compose a title as `Title.compose` does. -/
@[simp]
theorem listing_compose : listing.compose = Title.compose := rfl

/-- linger's listings give the attention a title shows as `Title.attention` does. -/
@[simp]
theorem listing_attention : listing.attention = Title.attention := rfl

/-- linger's listings name the sessions an alert names as `Alert.announce` does. -/
@[simp]
theorem listing_announce : listing.announce = Alert.announce := rfl

/-- linger's listings write a notification as `Alert.notification` does. -/
@[simp]
theorem listing_notification : listing.notification = Alert.notification := rfl

/-- linger's listings hold a late daemon's attention as `Alert.held` does. -/
@[simp]
theorem listing_held : listing.held = Alert.held := rfl

end Linger.Display
