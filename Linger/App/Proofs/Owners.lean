module

import Linger.Session.CoreCode.Handoff
import Linger.App.CoreSpec.Owners
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.App.Proofs.Status
import all Linger.Session.Proofs.Leaves
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Status
import Linger.Session.Proofs.Machine

namespace Linger.App

open Linger.Session

theorem fields_from_owners_holds {reportedFg seenFg : UInt32 → Option Foreground}
    (foreground : Pty.Foreground reportedFg seenFg) {reportedEcho setEcho : UInt32 → Option Bool}
    (echo : Pty.Echo reportedEcho setEcho) {received : Nat → List (List UInt8) → List (List UInt8)}
    (whole : Os.Dgram.Whole received) :
    FieldsFromOwners cli State.boot Handoff.load step State.fieldList infoFields State.metadata
      State.owned State.seen State.terminal State.scanner State.peers State.client?
      Terminal.Mediation.feed Terminal.Vt.Vt.windowTitle reportedFg seenFg reportedEcho setEcho
      received := by
  rw [FieldsFromOwners, cli_fields]
  refine
    ⟨Fields.keys_nodup, Fields.sources_listed, Fields.kind_shown, Fields.user_one_writer,
      fun _ _ _ => rfl, fun vt fields metadata evs => ?_, fun _ _ s _ =>
      ⟨seen_progress s, seen_running s, seen_asks s, fun master ob fg read found => ?_,
        fun master ob on read found => ?_, fun ev => ⟨step_fields_kept s ev, ?_⟩⟩,
      fun vt fields metadata evs sent fits heard => ?_,
      fun vt vt' fields fields' metadata evs evs' kept owned => ?_, fun _ _ _ => rfl, fun _ _ s _ =>
      ⟨Fields.infoFields_texts s, step_metaKv s⟩, rfl⟩
  · obtain ⟨rest, info, own⟩ :=
      Fields.infoFields_own (trace step (State.boot vt fields metadata) evs).1
    rw [Fields.trace_metaKv, boot_metaKv] at info
    exact ⟨rest, info, own⟩
  · rw [found] at read
    exact ⟨fg, foreground master fg found, infoFields_foreground s ob read⟩
  · rw [found] at read
    exact ⟨on, echo master on found, infoFields_echo s ob read⟩
  · exact
      ⟨fun chunk hev => by
        subst hev
        exact step_ptyOut_owned s chunk, fun o hev => by
        subst hev
        exact step_observed_owned s o, fun d hev => by
        subst hev
        exact step_notified_owned s d, fun id m hev => by
        subst hev
        exact step_msg_owned s id m, fun id m c hev hc fresh looks => by
        subst hev
        exact step_msg_look_owned s id hc fresh looks, fun out seen message heard =>
        step_owned_kept s ev out seen message heard, fun chunk hev => by
        subst hev
        exact step_ptyOut_unseen s chunk, fun id m c hev hc fresh looks => by
        subst hev
        exact step_msg_look_unseen s id hc fresh looks, fun out raised =>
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

namespace FieldsFromOwners

variable {V S H P : Type} {C : Cli} {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × H)} {step : S → Event → S × List (Effect P)}
  {fieldList infoFields metaKv : S → List (String × String)} {owned : S → Owned} {seen : S → Seen}
  {terminal : S → V} {scanner : S → Terminal.Mediation.Scan} {roster : S → List Peer}
  {client? : S → Nat → Option Peer}
  {mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V}
  {windowTitle : V → String} {reportedFg seenFg : UInt32 → Option Foreground}
  {reportedEcho setEcho : UInt32 → Option Bool}
  {received : Nat → List (List UInt8) → List (List UInt8)}

theorem quiet
    (h :
      ∀ reportedFg seenFg : UInt32 → Option Foreground,
        Pty.Foreground reportedFg seenFg →
          ∀ reportedEcho setEcho : UInt32 → Option Bool,
            Pty.Echo reportedEcho setEcho →
              ∀ received : Nat → List (List UInt8) → List (List UInt8),
                Os.Dgram.Whole received →
                  FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal
                    scanner roster client? mediate windowTitle reportedFg seenFg reportedEcho
                    setEcho received) :
    FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner roster
      client? mediate windowTitle (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ sent => sent) :=
  h _ _ (fun _ _ found => found) _ _ (fun _ _ found => found) _ fun _ _ _ => rfl

theorem step_fields_kept
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {o : Origin V} {pre : List Event} {s : S} (reached : reach boot load step o pre = some s)
    (ev : Event) : fieldList (step s ev).1 = fieldList s :=
  ((h.2.2.2.2.2.2.1 o pre s reached).2.2.2.2.2 ev).1

theorem started_by_kept
    (h :
      FieldsFromOwners C boot load step fieldList infoFields metaKv owned seen terminal scanner
        roster client? mediate windowTitle reportedFg seenFg reportedEcho setEcho received)
    {Q : Session.Process} (asked : Start.RunsWhatWasAsked Q) (vt vt' : V)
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
    rw [info, List.lookup_append, unnamed, Option.none_or, ← lookup_filter recordField rest own,
      records, lookup_filter recordField _ own, kept]
  have unstarted (pid created : String) (saved : Option String) :
    (Q.metadata name pid created cmd dir saved).lookup "started_by" = none := by
    rw [asked.2.2.1]
    cases saved with
    | none => simp [Start.metadataOf]
    | some d => by_cases same : d = dir <;> simp [Start.metadataOf, Option.filter, same]
  refine ⟨?_, ?_⟩
  · rw [reads _ _ _ _ (unstarted pid created saved), asked.2.2.2.1]
    simp [recordField, maxFields]
  · rw [reads _ _ _ _ (unstarted pid' created' saved'), kept, asked.2.2.2.1]
    simp [recordField, maxFields]

end FieldsFromOwners

end Linger.App
