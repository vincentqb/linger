module

import Linger.Session.CoreCode.Handoff
import Linger.App.CoreSpec.Owners
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.App.Proofs.Status
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Status
import Linger.Session.Proofs.Machine

/-! # Where a session's fields come from

A session's own fields are the start's and no event changes them, its record begins with the
metadata it holds, which a boot takes from the start and no event changes, and past it holds them
under their keys, what its program owns changes only by the program's own signals and reads the
world the operating system reported, and the field table gives each key one owner
(`App.FieldsFromOwners`); `fields_from_owners` takes the place of the headlines that stated each of
them over every state, which are derived here at every state a machine that meets it reaches, those
that read a status with `status_declared`, and the one that a record keeps who started it with
`runs_what_was_asked`. -/

namespace Linger.App

open Linger.Session

/-- **A session's fields come from their owners** (`fields_from_owners`), of linger's session,
whatever the operating system reports of a terminal's foreground and echo and whatever a
notification socket reads, as the world claims say. -/
theorem fields_from_owners_holds {reportedFg seenFg : UInt32 → Option Foreground}
    (foreground : Pty.Foreground reportedFg seenFg) {reportedEcho setEcho : UInt32 → Option Bool}
    (echo : Pty.Echo reportedEcho setEcho) {received : Nat → List (List UInt8) → List (List UInt8)}
    (whole : Os.Dgram.Whole received) :
    FieldsFromOwners cli State.boot Handoff.load step State.fieldList infoFields State.metadata
      State.owned State.seen State.terminal State.scanner State.roster State.client?
      Wire.Decoder.feed Terminal.Mediation.feed Terminal.Vt.Vt.windowTitle reportedFg seenFg
      reportedEcho setEcho received := by
  rw [FieldsFromOwners, cli_fields]
  refine
    ⟨Fields.keys_nodup, Fields.sources_listed, Fields.kind_shown, Fields.user_one_writer,
      fun _ _ _ => rfl, fun vt fields metadata evs => ?_, fun _ _ s _ =>
      ⟨seen_progress s, seen_running s, seen_asks s, fun master ob fg read found => ?_,
        fun master ob on read found => ?_, fun ev => ⟨step_fields_kept s ev, ?_⟩⟩,
      fun vt fields metadata evs sent fits heard => ?_,
      fun vt vt' fields fields' metadata evs evs' kept owned => ?_, fun _ _ _ => rfl, fun _ _ s _ =>
      ⟨(Fields.infoFields_own s).imp fun _ own => own.1, step_metaKv s⟩⟩
  · obtain ⟨rest, info, own⟩ :=
      Fields.infoFields_own (trace step (State.boot vt fields metadata) evs).1
    rw [Fields.trace_metaKv, boot_metaKv] at info
    exact ⟨rest, info, own⟩
  · rw [found] at read
    exact ⟨fg, foreground master fg found, infoFields_foreground s ob read⟩
  · rw [found] at read
    exact ⟨echo master on found, infoFields_echo s ob read⟩
  · exact
      ⟨fun chunk hev => by
        subst hev
        exact step_ptyOut_owned s chunk, fun o hev => by
        subst hev
        exact step_observed_owned s o, fun d hev => by
        subst hev
        exact step_notified_owned s d, fun id chunk hev => by
        subst hev
        exact step_bytes_owned s id chunk, fun id chunk c dec m hev hc fresh read healthy looks =>
        by
        subst hev
        exact step_look_owned s id chunk hc fresh read healthy looks, fun id m hev => by
        subst hev
        exact step_msg_owned s id m, fun id m c hev hc fresh unanswered looks => by
        subst hev
        exact step_msg_look_owned s id hc fresh unanswered looks, fun out seen read message heard =>
        step_owned_kept s ev out seen read message heard, fun chunk hev => by
        subst hev
        exact step_ptyOut_unseen s chunk, fun id chunk c dec m hev hc fresh read healthy looks => by
        subst hev
        exact step_look_unseen s id chunk hc fresh read healthy looks,
        fun id m c hev hc fresh unanswered looks => by
        subst hev
        exact step_msg_look_unseen s id hc fresh unanswered looks, fun out raised =>
        step_unseen_raised s ev out raised⟩
  · have sent' : Notify.heard evs = sent := heard.trans (whole _ _ fits)
    obtain ⟨ready, status⟩ := trace_notified (State.boot vt fields metadata) evs
    rw [ready, status, sent']
    exact ⟨rfl, Option.or_none⟩
  · rw [Fields.infoFields_programs _
        (by
          rw [Fields.trace_metaKv]; exact kept),
      Fields.infoFields_programs _
        (by
          rw [Fields.trace_metaKv]; exact kept),
      owned]

/-! ## A message reads as a read of its one frame -/

/-- The look `fields_from_owners` reads in a message is the one it reads in a read of the message's
one frame: from a connection `client?` finds, whose frames `feed` decodes from its record's decoder
to exactly that message, the read holds a look exactly when the message is one. -/
theorem FieldsFromOwners.look_msg (feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg)
    (client? : Nat → Option Client) {id : Nat} {c : Client} {chunk : List UInt8}
    {dec : Wire.Decoder} {m : Wire.Msg} (hc : client? id = some c)
    (read : feed c.decoder chunk = (dec, [m])) :
    (∃ c, client? id = some c ∧ ∃ m' ∈ (feed c.decoder chunk).2, m'.Looks) ↔
      (∃ c, client? id = some c) ∧ m.Looks := by
  constructor
  · rintro ⟨c', hc', m', mem, looks⟩
    rw [hc] at hc'
    cases hc'
    rw [read] at mem
    rw [List.mem_singleton.mp mem] at looks
    exact ⟨⟨c, hc⟩, looks⟩
  · rintro ⟨-, looks⟩
    refine ⟨c, hc, m, ?_, looks⟩
    rw [read]
    exact List.mem_singleton_self m

/-- **The look conjuncts of `fields_from_owners` read a message as a read of its one frame**, of
linger's session: at a record whose decoder holds nothing and which answered no request, among
records with distinct identifiers, the framer reads a message's frame as that message alone, a read
of the frame steps as the message does (`Session.step_frame_msg`), and it holds a look exactly
when the message is one, so that each look conjunct over the message says what the one over the
read says. -/
theorem look_frame_msg {s : State} (nodup : (s.clients.map (·.id)).Nodup) {id : Nat} {c : Client}
    (hc : s.client? id = some c) (empty : c.decoder = {}) (unanswered : c.answered = false)
    {m : Wire.Msg} (fits : m.Fits) :
    Wire.Decoder.feed c.decoder (wire.encode m) = ({}, [m]) ∧
      step s (.bytes id (wire.encode m)) = step s (.msg id m) ∧
      ((∃ c,
          s.client? id = some c ∧
            ∃ m' ∈ (Wire.Decoder.feed c.decoder (wire.encode m)).2, m'.Looks) ↔
        (∃ c, s.client? id = some c) ∧ m.Looks) :=
  ⟨wire_feed_frame empty fits, step_frame_msg nodup hc empty unanswered fits,
    FieldsFromOwners.look_msg Wire.Decoder.feed s.client? hc (wire_feed_frame empty fits)⟩

namespace FieldsFromOwners

variable {V S H P : Type} {C : Cli} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × H)} {step : S → Event → S × List (Effect P)}
  {fieldList infoFields metaKv : S → List (String × String)} {owned : S → Owned} {seen : S → Seen}
  {terminal : S → V} {scanner : S → Terminal.Mediation.Scan} {roster : S → List Client}
  {client? : S → Nat → Option Client}
  {feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}
  {windowTitle : V → String} {reportedFg seenFg : UInt32 → Option Foreground}
  {reportedEcho setEcho : UInt32 → Option Bool}
  {received : Nat → List (List UInt8) → List (List UInt8)}

/-- A machine that meets `fields_from_owners` under every behaviour its world claims admit meets it
in a world that reports no foreground and no echo and reads every datagram whole, the world the
kills read. -/
theorem quiet
    (h :
      ∀ reportedFg seenFg : UInt32 → Option Foreground,
        Pty.Foreground reportedFg seenFg →
          ∀ reportedEcho setEcho : UInt32 → Option Bool,
            Pty.Echo reportedEcho setEcho →
              ∀ received : Nat → List (List UInt8) → List (List UInt8),
                Os.Dgram.Whole received →
                  FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal
                    scanner roster client? feed mediate windowTitle reportedFg seenFg reportedEcho
                    setEcho received) :
    FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner roster
      client? feed mediate windowTitle (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ sent => sent) :=
  h _ _ (fun _ _ found => found) _ _ (fun _ _ found => found) _ fun _ _ _ => rfl

/-- **`step_fields_kept`, which `fields_from_owners` replaced, at every state the machine
reaches**: no event changes the session's own fields. -/
theorem step_fields_kept
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) : fieldList (step s ev).1 = fieldList s :=
  ((h.2.2.2.2.2.2.1 o pre s reached).2.2.2.2.2 ev).1

/-- **`started_by_kept`, which `fields_from_owners` and `runs_what_was_asked` replaced**: of a
machine that meets the first and a start that meets the second, the record of a session started
new names who started it through every trace, and so does the record of a session booted with the
fields that one kept, as a resume boots, through every trace of its own. -/
theorem started_by_kept
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {version : String} {Q : Session.Process} (asked : Start.RunsWhatWasAsked version Q) (vt vt' : V)
    (starter name pid created cmd dir pid' created' : String) (saved saved' : Option String)
    (evs evs' : List Event) :
    (infoFields
              (trace step (boot vt (Q.started starter) (Q.metadata name pid created cmd dir saved))
                  evs).1).lookup
          "started_by" =
        some starter ∧
      (infoFields
              (trace step
                  (boot vt'
                    (fieldList
                      (trace step
                          (boot vt (Q.started starter) (Q.metadata name pid created cmd dir saved))
                          evs).1)
                    (Q.metadata name pid' created' cmd dir saved'))
                  evs').1).lookup
          "started_by" =
        some starter := by
  have own : recordField "started_by" = true := by simp [recordField]
  have kept (v : V) (fs md : List (String × String)) (es : List Event) :
    fieldList (trace step (boot v fs md) es).1 = (fs.filter (recordField ·.1)).take maxFields := by
    have run :
      ∀ (pre : List Event) (s : S),
        reach boot load step (.boot v fs md) pre = some s →
          fieldList (trace step s es).1 = fieldList s := by
      induction es with
      | nil => exact fun _ _ _ => rfl
      | cons ev es ih =>
        intro pre s reached
        have next : reach boot load step (.boot v fs md) (pre ++ [ev]) = some (step s ev).1 := by
          rw [reach_snoc, reached]
          rfl
        exact (ih _ _ next).trans (FieldsFromOwners.step_fields_kept h reached ev)
    rw [run [] (boot v fs md) rfl, h.2.2.2.2.1 v fs md]
  have reads (v : V) (fs md : List (String × String)) (es : List Event)
    (unnamed : md.lookup "started_by" = none) :
    (infoFields (trace step (boot v fs md) es).1).lookup "started_by" =
      ((fs.filter (recordField ·.1)).take maxFields).lookup "started_by" := by
    obtain ⟨rest, info, records⟩ := h.2.2.2.2.2.1 v fs md es
    rw [info, List.lookup_append, unnamed, Option.none_or, ←
      Fields.lookup_filter_recordField rest own, records, Fields.lookup_filter_recordField _ own,
      kept]
  have unstarted (pid created : String) (saved : Option String) :
    (Q.metadata name pid created cmd dir saved).lookup "started_by" = none := by
    rw [asked.2.2.2.1]
    cases saved with
    | none => simp [Start.metadataOf]
    | some d => by_cases same : d = dir <;> simp [Start.metadataOf, Option.filter, same]
  refine ⟨?_, ?_⟩
  · rw [reads _ _ _ _ (unstarted pid created saved), asked.2.2.2.2]
    simp [recordField, maxFields]
  · rw [reads _ _ _ _ (unstarted pid' created' saved'), kept, asked.2.2.2.2]
    simp [recordField, maxFields]

/-- **`info_foreground`, which `fields_from_owners` replaced, at every state the machine
reaches**: once the daemon reads the world, `info` names the foreground the operating system
reported, as the process sees it. -/
theorem info_foreground
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (master : UInt32) (ob : Observation) (read : ob.foreground = reportedFg master)
    {fg : Foreground} (found : reportedFg master = some fg) :
    ∃ process,
      seenFg master = some process ∧
        ("fg", String.intercalate " " process.argv) ∈ infoFields (step s (.observed ob)).1 ∧
        ("fgpid", toString process.pid) ∈ infoFields (step s (.observed ob)).1 ∧
        ("fgdir", process.dir) ∈ infoFields (step s (.observed ob)).1 :=
  (h.2.2.2.2.2.2.1 o pre s reached).2.2.2.1 master ob fg read found

/-- **`info_echo`, which `fields_from_owners` replaced, at every state the machine reaches**:
once the daemon reads the world, `info` says whether the terminal echoes, as the program set it.
-/
theorem info_echo
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (master : UInt32) (ob : Observation) (read : ob.echo = reportedEcho master) {on : Bool}
    (found : reportedEcho master = some on) :
    setEcho master = some on ∧ ("echo", toString on) ∈ infoFields (step s (.observed ob)).1 :=
  (h.2.2.2.2.2.2.1 o pre s reached).2.2.2.2.1 master ob on read found

/-- **`unseen_lines`, which `fields_from_owners` replaced, at every state the machine reaches**:
output while nobody is attached raises the unseen lines exactly when it adds lines to the
history, a lone look clears them, in a read or in a message from a record that answered no
request, and no other event raises them. -/
theorem unseen_lines
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) :
    (∀ chunk,
        ev = .ptyOut chunk →
          (seen (step s ev).1).unseen =
            (!seenBy (roster s) &&
              ((seen s).unseen || (mediate (terminal s) (scanner s) chunk).lines))) ∧
      (∀ (id : Nat) (chunk : List UInt8) (c : Client) (dec : Wire.Decoder) (m : Wire.Msg),
        ev = .bytes id chunk →
          client? s id = some c →
          c.attached = false →
          feed c.decoder chunk = (dec, [m]) →
          dec.errored = false → m.Looks → (seen (step s ev).1).unseen = false) ∧
      (∀ (id : Nat) (m : Wire.Msg) (c : Client),
        ev = .msg id m →
          client? s id = some c →
          c.attached = false → c.answered = false → m.Looks → (seen (step s ev).1).unseen = false) ∧
      ((∀ chunk, ev ≠ .ptyOut chunk) →
        (seen (step s ev).1).unseen = true → (seen s).unseen = true) :=
  ((h.2.2.2.2.2.2.1 o pre s reached).2.2.2.2.2 ev).2.2.2.2.2.2.2.2.2

/-- **`step_owned`, which `fields_from_owners` replaced, at every state the machine reaches**:
what the program owns changes only by its own signals, and a status that declares what it shows
asks exactly when the program asked since the last look. -/
theorem step_owned
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {statuses : Display.Statuses} {listings : Display.Listings}
    (d : StatusDeclared statuses listings) {o : Origin V} {pre : List Event} {s : S}
    (reached : reach boot load step o pre = some s) (ev : Event) :
    (∀ chunk,
        ev = .ptyOut chunk →
          owned (step s ev).1 =
            (owned s).hear (windowTitle (mediate (terminal s) (scanner s) chunk).vt)
              (mediate (terminal s) (scanner s) chunk).asks
              (mediate (terminal s) (scanner s) chunk).notice
              (mediate (terminal s) (scanner s) chunk).progress
              (mediate (terminal s) (scanner s) chunk).marks (seenBy (roster s))) ∧
      (∀ ob, ev = .observed ob → owned (step s ev).1 = (owned s).observe ob) ∧
      (∀ d, ev = .notified d → owned (step s ev).1 = (owned s).notify d) ∧
      (∀ id chunk,
        ev = .bytes id chunk →
          owned (step s ev).1 = owned s ∨
            owned (step s ev).1 = (owned s).look ∧
              ∃ c, client? s id = some c ∧ ∃ m ∈ (feed c.decoder chunk).2, m.Looks) ∧
      (∀ (id : Nat) (chunk : List UInt8) (c : Client) (dec : Wire.Decoder) (m : Wire.Msg),
        ev = .bytes id chunk →
          client? s id = some c →
          c.attached = false →
          feed c.decoder chunk = (dec, [m]) →
          dec.errored = false → m.Looks → owned (step s ev).1 = (owned s).look) ∧
      (∀ id m,
        ev = .msg id m →
          owned (step s ev).1 = owned s ∨
            owned (step s ev).1 = (owned s).look ∧ (∃ c, client? s id = some c) ∧ m.Looks) ∧
      (∀ (id : Nat) (m : Wire.Msg) (c : Client),
        ev = .msg id m →
          client? s id = some c →
          c.attached = false →
          c.answered = false → m.Looks → owned (step s ev).1 = (owned s).look) ∧
      ((∀ chunk, ev ≠ .ptyOut chunk) →
        (∀ ob, ev ≠ .observed ob) →
        (∀ id chunk, ev ≠ .bytes id chunk) →
        (∀ id m, ev ≠ .msg id m) → (∀ d, ev ≠ .notified d) → owned (step s ev).1 = owned s) ∧
      ((statuses.classify
              { progress := (seen s).progress, running := (seen s).running,
                unseen := (seen s).unseen, asks := (seen s).asks }).attention =
          .asked ↔
        (owned s).asks = true) := by
  have hb := h.2.2.2.2.2.2.1 o pre s reached
  obtain ⟨-, heard, observed, notified, bytes, look, msg, msgLook, kept, -⟩ := hb.2.2.2.2.2 ev
  refine
    ⟨heard, observed, notified, bytes, look, msg, msgLook, kept,
      (d.attention_iff _ .asked).trans ?_⟩
  rw [← hb.2.2.1]
  exact Iff.rfl

/-- **`working_declared`, which `fields_from_owners` replaced, at every state the machine
reaches**: a session works exactly while its program declares progress under way, or declares
none while its shell's marks say a command runs, of a status that declares what it shows. -/
theorem working_declared
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {statuses : Display.Statuses} {listings : Display.Listings}
    (d : StatusDeclared statuses listings) {o : Origin V} {pre : List Event} {s : S}
    (reached : reach boot load step o pre = some s) :
    (seen s).progress = (owned s).progress ∧
      (seen s).running = (owned s).commands.running.isSome ∧
      ((statuses.classify
              { progress := (seen s).progress, running := (seen s).running,
                unseen := (seen s).unseen, asks := (seen s).asks }).state =
          .working ↔
        (owned s).progress = some .normal ∨
          (owned s).progress = some .indeterminate ∨
          (owned s).progress = none ∧ (owned s).commands.running.isSome = true) := by
  have hb := h.2.2.2.2.2.2.1 o pre s reached
  refine ⟨hb.1, hb.2.1, (d.state_iff _ .working).trans ?_⟩
  rw [hb.1, hb.2.1]
  simp [Display.Status.State.Is]

/-- **`progress_status`, which `fields_from_owners` replaced, at every state the machine
reaches**: the progress a session sees is the last its program declared, no event but output
changes it, and each declared state has its own status, of a status that declares what it
shows. -/
theorem progress_status
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? feed mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {statuses : Display.Statuses} {listings : Display.Listings}
    (d : StatusDeclared statuses listings) {o : Origin V} {pre : List Event} {s : S}
    (reached : reach boot load step o pre = some s) (ev : Event) :
    (∀ chunk,
        ev = .ptyOut chunk →
          (seen (step s ev).1).progress =
            ((mediate (terminal s) (scanner s) chunk).progress).getD (seen s).progress) ∧
      ((∀ chunk, ev ≠ .ptyOut chunk) → (seen (step s ev).1).progress = (seen s).progress) ∧
      (((seen s).progress = some .error →
          (statuses.classify
                { progress := (seen s).progress, running := (seen s).running,
                  unseen := (seen s).unseen, asks := (seen s).asks }).state =
            .errored) ∧
        ((seen s).progress = some .paused →
          (statuses.classify
                { progress := (seen s).progress, running := (seen s).running,
                  unseen := (seen s).unseen, asks := (seen s).asks }).state =
            .paused) ∧
        ((seen s).progress = some .normal ∨ (seen s).progress = some .indeterminate →
          (statuses.classify
                { progress := (seen s).progress, running := (seen s).running,
                  unseen := (seen s).unseen, asks := (seen s).asks }).state =
            .working)) := by
  have hb := h.2.2.2.2.2.2.1 o pre s reached
  have next : reach boot load step o (pre ++ [ev]) = some (step s ev).1 := by
    rw [reach_snoc, reached]
    rfl
  have hb' := h.2.2.2.2.2.2.1 o (pre ++ [ev]) _ next
  obtain ⟨-, heard, observed, notified, bytes, -, msg, -, kept, -⟩ := hb.2.2.2.2.2 ev
  refine
    ⟨fun chunk hev => by
      rw [hb'.1, heard chunk hev, hb.1]
      rfl, fun out => ?_,
      ⟨fun herr => (d.state_iff _ .errored).mpr (by simp [Display.Status.State.Is, herr]),
        fun hpaused => (d.state_iff _ .paused).mpr (by simp [Display.Status.State.Is, hpaused]),
        fun hwork =>
        (d.state_iff _ .working).mpr
          (by rcases hwork with hwork | hwork <;> simp [Display.Status.State.Is, hwork])⟩⟩
  rw [hb'.1, hb.1]
  cases ev
  case ptyOut chunk => exact absurd rfl (out chunk)
  case observed ob => simp only [observed ob rfl, Owned.observe]
  case notified datagram => simp only [notified datagram rfl, Owned.notify]
  case bytes id chunk => rcases bytes id chunk rfl with e | ⟨e, -⟩ <;> simp only [e, Owned.look]
  case msg id m => rcases msg id m rfl with e | ⟨e, -⟩ <;> simp only [e, Owned.look]
  all_goals
    rw [kept (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)]

end FieldsFromOwners

end Linger.App
