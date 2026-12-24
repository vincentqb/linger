module

public import Linger.App.CoreSpec.JsonRpc
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.JsonRpc
import all Linger.App.CoreCode.Serve
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json
import Linger.App.Proofs.Codec
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Table
import all Linger.Session.CoreCode.Wire
import all Linger.Session.Proofs.Wire
import Linger.Session.CoreCode.Build
import Terminal.CoreCode.Mediation
import Linger.App.Proofs.InFlight

/-! # What each call of a line comes to

A line that opens no subscription and hands no control on to await its daemon's or its host's
answer performs exactly the requests its calls come to (`Line.slots`), and gets, once they answered,
the response JSON-RPC gives it with each call's answer at its own place (`Line.answers`). Of any
connection, a line's calls come each to one slot, its answers are as many, and the results of the
requests it performs are among them, in ticket order. Of linger's, what a connection does with a
line agrees with what its calls come to, call by call, unless the line opens a subscription or
hands a control on to await. -/

namespace Linger.App.Serve

open ExactJSON (Value)

/-! ## Of any connection -/

public section

/-- A line's calls come each to one slot. -/
theorem Line.calls_length {D : Type} (J : Json) (phase : Phase) (ctx : Option (Option Id)) :
    ∀ (h : Line.Held D) (ms : List Method), (Line.calls J phase ctx h ms).length = ms.length
  | _, [] => rfl
  | h, m :: ms => by simp only [Line.calls, List.length_cons, Line.calls_length J phase ctx _ ms]

/-- **What each call of a line comes to**: the handshake's call, alone, gets its answer, and each
call of any other line comes to what `Line.calls` says. -/
theorem Line.slots_cases {D : Type} (J : Json) (linger : String) (build : Nat) (phase : Phase)
    (subscription : Option Id) (watching : Id → Option (Watch D))
    (read : Except ExactJSON.ReadError Value) :
    (∃ asked m,
        single read = some asked ∧
          Calls J.reader read = [m] ∧
          m.greets = true ∧
          Line.slots J linger build phase subscription watching read =
            [.now (Line.greet linger build phase asked m)]) ∨
      Line.slots J linger build phase subscription watching read =
        Line.calls J phase (single read) { subscription, watching, performed := 0 }
          (Calls J.reader read) := by
  unfold Line.slots
  cases hs : single read with
  | none => exact .inr rfl
  | some asked =>
    cases hc : Calls J.reader read with
    | nil => exact .inr rfl
    | cons m rest =>
      cases rest with
      | cons m' rest' => exact .inr rfl
      | nil =>
        by_cases hg : m.greets = true
        · exact .inl ⟨asked, m, rfl, rfl, hg, by simp [hg]⟩
        · exact .inr (by simp [hg])

/-- A line's calls come each to one slot: as many slots as calls. -/
theorem Line.slots_length {D : Type} (J : Json) (linger : String) (build : Nat) (phase : Phase)
    (subscription : Option Id) (watching : Id → Option (Watch D))
    (read : Except ExactJSON.ReadError Value) :
    (Line.slots J linger build phase subscription watching read).length =
      (Calls J.reader read).length := by
  rcases Line.slots_cases J linger build phase subscription watching read with
    ⟨asked, m, -, hc, -, h⟩ | h
  · rw [h, hc]
    rfl
  · rw [h, Line.calls_length]

/-- A line's answers are as many as its slots. -/
theorem Line.answers_length (result : Api.Found → Shows → Value)
    (results : Nat → Api.Found × Shows) :
    ∀ (slots : List Line.Slot) (tickets : List Nat),
      (Line.answers result results slots tickets).length = slots.length
  | [], _ => rfl
  | .now _ :: slots, tickets => by
    simp only [Line.answers, List.length_cons, Line.answers_length result results slots tickets]
  | .performs .. :: slots, _ :: tickets => by
    simp only [Line.answers, List.length_cons, Line.answers_length result results slots tickets]
  | .performs .. :: slots, [] => by
    simp only [Line.answers, List.length_cons, Line.answers_length result results slots []]

/-- The requests of a slot, then of those after it. -/
theorem Line.requests_cons (slot : Line.Slot) (slots : List Line.Slot) :
    Line.requests (slot :: slots) = Line.requests [slot] ++ Line.requests slots := by
  cases slot <;> simp [Line.requests]

/-- **The results of a line's tickets are among its answers, in order**, when its calls perform as
many requests as it has tickets, or more. -/
theorem Line.answers_sublist (result : Api.Found → Shows → Value)
    (results : Nat → Api.Found × Shows) :
    ∀ (slots : List Line.Slot) (tickets : List Nat),
      tickets.length ≤ (Line.requests slots).length →
        (tickets.map fun ticket =>
              (.ok (result (results ticket).1 (results ticket).2) :
                Except ExactJSON.RPC.Error Value)).Sublist
          (Line.answers result results slots tickets)
  | [], tickets, few => by
    have none : tickets = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa [Line.requests] using few))
    subst none
    exact List.Sublist.slnil
  | .now answer :: slots, tickets, few => by
    simp only [Line.answers]
    refine (Line.answers_sublist result results slots tickets ?_).cons _
    simpa [Line.requests] using few
  | .performs method request input :: slots, ticket :: tickets, few => by
    simp only [Line.answers, List.map_cons]
    refine (Line.answers_sublist result results slots tickets ?_).cons_cons _
    simp only [Line.requests, List.filterMap_cons, List.length_cons] at few ⊢
    omega
  | .performs .. :: slots, [], _ => by
    simp only [List.map_nil]
    exact List.nil_sublist _

/-- A line's effects perform a request for each of its tickets, and maybe more. -/
theorem tickets_length_le :
    ∀ effects : List Effect, (tickets effects).length ≤ (performed effects).length
  | [] => Nat.le_refl 0
  | e :: effects => by
    have ih := tickets_length_le effects
    cases e
    case perform asker method request input client =>
      cases asker <;> simp [tickets, performed] at ih ⊢ <;> omega
    all_goals simpa [tickets, performed] using ih

end

/-! ## Of linger's connection -/

/-- Whether a line's effects open a subscription, or hand a control on to await its daemon's or its
host's answer: what `Line.slots` leaves out. -/
def Unscoped (effects : List Effect) : Prop :=
  (∃ id method request input client,
      Effect.perform (.stream id) method request input client ∈ effects) ∨
    ∃ key asker messages,
      Effect.relay key (some asker) messages ∈ effects ∨
        Effect.forward key (some asker) messages ∈ effects

theorem Unscoped.left {a : List Effect} (b : List Effect) (u : Unscoped a) : Unscoped (a ++ b) := by
  rcases u with ⟨id, method, request, input, client, held⟩ | ⟨key, asker, messages, held | held⟩
  · exact .inl ⟨id, method, request, input, client, List.mem_append_left _ held⟩
  · exact .inr ⟨key, asker, messages, .inl (List.mem_append_left _ held)⟩
  · exact .inr ⟨key, asker, messages, .inr (List.mem_append_left _ held)⟩

theorem Unscoped.right (a : List Effect) {b : List Effect} (u : Unscoped b) :
    Unscoped (a ++ b) := by
  rcases u with ⟨id, method, request, input, client, held⟩ | ⟨key, asker, messages, held | held⟩
  · exact .inl ⟨id, method, request, input, client, List.mem_append_right _ held⟩
  · exact .inr ⟨key, asker, messages, .inl (List.mem_append_right _ held)⟩
  · exact .inr ⟨key, asker, messages, .inr (List.mem_append_right _ held)⟩

/-- How a connection's state stands to what the calls of a line before a call left (`Line.Held`),
the line's first ticket `start`: the same subscription and watches, and its next ticket past the
requests the line performed. -/
structure Holds (start : Nat) (s : State) (h : Line.Held Session.Wire.Decoder) : Prop where
  /-- The same subscription. -/
  subscription : h.subscription = s.subscription
  /-- The same watches. -/
  watching : h.watching = s.watching
  /-- The next ticket past the requests the line performed. -/
  next : s.nextTicket = start + h.performed

/-- How a call's slot stands to what the call comes to: the same answer at once, or a request
performed under a ticket. -/
inductive Agrees : Slot → Line.Slot → Prop where
  /-- The same result at once. -/
  |
  ok (found : Api.Found) (shows : Shows) :
    Agrees (.now (.ok (found, shows))) (.now (.ok (result found shows)))
  /-- The same error at once. -/
  | error (e : ExactJSON.RPC.Error) : Agrees (.now (.error e)) (.now (.error e))
  /-- A request performed under a ticket. -/
  |
  later (ticket : Nat) (method : String) (request : Api.Request) (input : List UInt8) :
    Agrees (.later ticket) (.performs method request input)

/-- How a line's slots stand to what its calls come to: each as `Agrees` says, in order. -/
inductive AllAgree : List Slot → List Line.Slot → Prop where
  /-- No slots. -/
  | nil : AllAgree [] []
  /-- A slot, then the others. -/
  |
  cons {slot : Slot} {model : Line.Slot} {slots : List Slot} {models : List Line.Slot} :
    Agrees slot model → AllAgree slots models → AllAgree (slot :: slots) (model :: models)

/-- What a call does agrees with what it comes to, unless it opens a subscription or hands a
control on to await: the connection stands to what it leaves as before, the call's slot to what it
comes to, and the requests it performs are those it comes to. -/
abbrev CallAgrees (start : Nat) (r : State × List Effect × Slot)
    (l : Line.Slot × Line.Held Session.Wire.Decoder) : Prop :=
  Unscoped r.2.1 ∨ Holds start r.1 l.2 ∧ Agrees r.2.2 l.1 ∧ performed r.2.1 = Line.requests [l.1]

theorem Holds.drop {start : Nat} {s : State} {h : Line.Held Session.Wire.Decoder}
    (hold : Holds start s h) (key : Id) : Holds start (s.dropWatch key) (h.drop key)
    where
  subscription := hold.subscription
  watching := by
    funext id
    rw [dropWatch_watching]
    simp only [Line.Held.drop, hold.watching]
  next := hold.next

theorem performed_append (a b : List Effect) :
    performed (a ++ b) = performed a ++ performed b := List.filterMap_append

theorem performed_respond (l : List Value) : performed (l.map Effect.respond) = [] := by
  simp [performed]

theorem performed_settle (link : Link) : performed link.settle = [] := by
  cases link <;> simp [Link.settle, Far.lost, performed]

/-- What a control's messages and what it carries stand to each other: the same refusal of its
params, or messages exactly when it carries any. -/
def Frames (messages : Except String (List Session.Wire.Msg)) (carries : Except String Bool) :
    Prop :=
  (∃ why, messages = .error why ∧ carries = .error why) ∨
    ∃ ms carry, messages = .ok ms ∧ carries = .ok carry ∧ (ms = [] ↔ carry = false)

theorem keys_frames (data : String) : Frames (keyFrames data) (Line.keys data) := by
  unfold keyFrames Line.keys
  cases Base64.decode data.toList with
  | none => exact .inl ⟨_, rfl, rfl⟩
  | some bytes =>
    refine .inr ⟨_, _, rfl, rfl, ?_⟩
    cases bytes <;> simp [Session.Wire.inputFrames, Session.Wire.inputChunks]

theorem size_frames (cols rows : Nat) : Frames (sizeFrames cols rows) (Line.size cols rows) := by
  unfold Line.size
  by_cases sizable : Sizable cols rows
  · rw [sizeFrames_sizable sizable, ite_eq_left sizable]
    exact .inr ⟨_, _, rfl, rfl, by simp⟩
  · rw [sizeFrames_unsizable sizable, ite_eq_right sizable]
    exact .inl ⟨_, rfl, rfl⟩

/-- `sessions/unsubscribe`, as its call comes to it. -/
theorem unsubscribe_agrees {start : Nat} {s : State} {h : Line.Held Session.Wire.Decoder}
    (hold : Holds start s h) (key : Id) :
    CallAgrees start (unsubscribe s key)
      (if h.subscription = some key ∨ (h.watching key).isSome then
        (.now (.ok (result .done {})), h.close key)
      else (.now (.error noSuchSubscription), h)) := by
  have hw : h.watching key = s.watching key := congrFun hold.watching key
  have hs : h.subscription = s.subscription := hold.subscription
  unfold unsubscribe
  by_cases named : s.subscription = some key ∨ (s.watching key).isSome
  · rw [ite_eq_left named,
      ite_eq_left
        (show h.subscription = some key ∨ (h.watching key).isSome by
          rw [hs, hw]; exact named)]
    refine .inr ⟨?_, .ok _ _, ?_⟩
    · by_cases opened : s.subscription = some key
      · rw [ite_eq_left opened]
        refine ⟨?_, ?_, hold.next⟩
        · show (if h.subscription = some key then none else h.subscription) = none
          rw [ite_eq_left (hs.trans opened)]
        · funext id
          rw [dropWatch_watching]
          show
            (if id = key then none else h.watching id) = (if id = key then none else s.watching id)
          rw [hold.watching]
      · rw [ite_eq_right opened]
        refine ⟨?_, ?_, hold.next⟩
        · show (if h.subscription = some key then none else h.subscription) = s.subscription
          rw [ite_eq_right
              (by
                rw [hs]; exact opened),
            hs]
        · funext id
          rw [dropWatch_watching]
          show
            (if id = key then none else h.watching id) = (if id = key then none else s.watching id)
          rw [hold.watching]
    · show performed _ = []
      cases hk : s.watching key with
      | none => rfl
      | some w =>
        cases w
        all_goals
          first
          | rfl
          | exact performed_settle _
  · rw [ite_eq_right named,
      ite_eq_right
        (show ¬(h.subscription = some key ∨ (h.watching key).isSome) by
          rw [hs, hw]; exact named)]
    exact .inr ⟨hold, .error _, rfl⟩

/-- **A control of an attach's conversation, as its call comes to it**, whose messages stand to
what it carries as `Frames` says. -/
theorem converse_agrees {start : Nat} (ctx : Option (Option Id)) {s : State}
    {h : Line.Held Session.Wire.Decoder} (hold : Holds start s h) (key : Id) (detach : Bool)
    {messages : Except String (List Session.Wire.Msg)} {carries : Except String Bool}
    (frames : Frames messages carries) :
    CallAgrees start (converse s ctx key detach messages)
      (Line.converse result ctx h key detach carries true) := by
  have hw : h.watching key = s.watching key := congrFun hold.watching key
  rcases frames with ⟨why, rfl, rfl⟩ | ⟨ms, carry, rfl, rfl, empty⟩
  · exact .inr ⟨hold, .error _, rfl⟩
  · unfold converse Line.converse
    dsimp only
    rw [hw]
    cases hk : s.watching key with
    | none => exact .inr ⟨hold, .error _, rfl⟩
    | some w =>
      cases w with
      | asked history => exact .inr ⟨hold, .error _, rfl⟩
      | screen told latest => exact .inr ⟨hold, .error _, rfl⟩
      | history pending => exact .inr ⟨hold, .error _, rfl⟩
      | attaching readOnly host =>
        cases detach
        · exact .inr ⟨hold, .error _, rfl⟩
        · exact .inr ⟨hold.drop key, .ok _ _, rfl⟩
      | tabling readOnly host decoder =>
        cases detach
        · exact .inr ⟨hold, .error _, rfl⟩
        · exact .inr ⟨hold.drop key, .ok _ _, rfl⟩
      | stream readOnly decoder pending link =>
        cases detach
        · cases readOnly
          · cases link with
            | near
              near =>
              simp only [Watch.converses, Watch.link?, Bool.false_eq_true, ↓reduceIte]
              cases ctx with
              | none => exact .inr ⟨hold, .error _, rfl⟩
              | some asker =>
                cases asker with
                | none => exact .inr ⟨hold, .ok _ _, rfl⟩
                | some n =>
                  by_cases hm : ms = []
                  · obtain rfl := empty.mp hm
                    subst hm
                    exact .inr ⟨hold, .ok _ _, rfl⟩
                  · have carried : carry = true := by
                      cases carry
                      · exact absurd (empty.mpr rfl) hm
                      · rfl
                    subst carried
                    by_cases room : (near.fenced ++ near.waiting).length < awaitCap
                    · refine .inl (.inr ⟨key, n, ms ++ near.fence, .inl ?_⟩)
                      simp only [fence, hm, room, ↓reduceIte]
                      exact List.mem_singleton.mpr rfl
                    · simp only [fence, hm, room, ↓reduceIte, Line.full, eq_self]
                      exact .inr ⟨hold, .error _, rfl⟩
            | far
              far =>
              simp only [Watch.converses, Watch.link?, Bool.false_eq_true, Bool.not_true,
                ↓reduceIte]
              cases ctx with
              | none => exact .inr ⟨hold, .error _, rfl⟩
              | some asker =>
                cases asker with
                | none => exact .inr ⟨hold, .ok _ _, rfl⟩
                | some n =>
                  by_cases hm : ms = []
                  · obtain rfl := empty.mp hm
                    subst hm
                    exact .inr ⟨hold, .ok _ _, rfl⟩
                  · have carried : carry = true := by
                      cases carry
                      · exact absurd (empty.mpr rfl) hm
                      · rfl
                    subst carried
                    by_cases room : (far.awaiting.map (·.owed)).sum + ms.length ≤ awaitCap
                    · refine .inl (.inr ⟨key, n, ms, .inr ?_⟩)
                      simp only [forward, hm, room, ↓reduceIte]
                      exact List.mem_singleton.mpr rfl
                    · simp only [forward, hm, room, ↓reduceIte, Line.full, eq_self]
                      exact .inr ⟨hold, .error _, rfl⟩
          · exact .inr ⟨hold, .error _, rfl⟩
        · exact .inr ⟨hold.drop key, .ok _ _, performed_settle link⟩
      | table readOnly version told latest pending decoder
        link =>
        cases detach
        · cases readOnly
          · cases link with
            | near
              near =>
              simp only [Watch.converses, Watch.link?, Bool.false_eq_true, ↓reduceIte]
              cases ctx with
              | none => exact .inr ⟨hold, .error _, rfl⟩
              | some asker =>
                cases asker with
                | none => exact .inr ⟨hold, .ok _ _, rfl⟩
                | some n =>
                  by_cases hm : ms = []
                  · obtain rfl := empty.mp hm
                    subst hm
                    exact .inr ⟨hold, .ok _ _, rfl⟩
                  · have carried : carry = true := by
                      cases carry
                      · exact absurd (empty.mpr rfl) hm
                      · rfl
                    subst carried
                    by_cases room : (near.fenced ++ near.waiting).length < awaitCap
                    · refine .inl (.inr ⟨key, n, ms ++ near.fence, .inl ?_⟩)
                      simp only [fence, hm, room, ↓reduceIte]
                      exact List.mem_singleton.mpr rfl
                    · simp only [fence, hm, room, ↓reduceIte, Line.full, eq_self]
                      exact .inr ⟨hold, .error _, rfl⟩
            | far
              far =>
              simp only [Watch.converses, Watch.link?, Bool.false_eq_true, Bool.not_true,
                ↓reduceIte]
              cases ctx with
              | none => exact .inr ⟨hold, .error _, rfl⟩
              | some asker =>
                cases asker with
                | none => exact .inr ⟨hold, .ok _ _, rfl⟩
                | some n =>
                  by_cases hm : ms = []
                  · obtain rfl := empty.mp hm
                    subst hm
                    exact .inr ⟨hold, .ok _ _, rfl⟩
                  · have carried : carry = true := by
                      cases carry
                      · exact absurd (empty.mpr rfl) hm
                      · rfl
                    subst carried
                    by_cases room : (far.awaiting.map (·.owed)).sum + ms.length ≤ awaitCap
                    · refine .inl (.inr ⟨key, n, ms, .inr ?_⟩)
                      simp only [forward, hm, room, ↓reduceIte]
                      exact List.mem_singleton.mpr rfl
                    · simp only [forward, hm, room, ↓reduceIte, Line.full, eq_self]
                      exact .inr ⟨hold, .error _, rfl⟩
          · exact .inr ⟨hold, .error _, rfl⟩
        · exact .inr ⟨hold.drop key, .ok _ _, performed_settle link⟩

/-- Whether a control's events fit a line to a host changes nothing of what it comes to but of an
attach or a table that converses writable over a bridge to a host. -/
theorem Line.converse_fits {D : Type} (result : Api.Found → Shows → Value)
    (ctx : Option (Option Id)) (h : Line.Held D) (key : Id) (detach : Bool)
    (carries : Except String Bool) (fits : Bool)
    (unbridged :
      ∀ w far,
        h.watching key = some w → w.converses = some false → w.link? = some (.far far) → False) :
    Line.converse result ctx h key detach carries fits =
      Line.converse result ctx h key detach carries true := by
  unfold Line.converse
  cases carries with
  | error why => rfl
  | ok carries =>
    dsimp only
    cases hk : h.watching key with
    | none => rfl
    | some w =>
      cases w with
      | asked history => rfl
      | screen told latest => rfl
      | history pending => rfl
      | attaching readOnly host => rfl
      | tabling readOnly host decoder => rfl
      | stream readOnly decoder pending link =>
        cases readOnly
        · cases link with
          | near near => rfl
          | far far => exact (unbridged _ far hk rfl rfl).elim
        · rfl
      | table readOnly version told latest pending decoder
        link =>
        cases readOnly
        · cases link with
          | near near => rfl
          | far far => exact (unbridged _ far hk rfl rfl).elim
        · rfl

/-- A control of an attach or a table that converses writable over a bridge to a host comes to
what its asker, its events' fit and what it carries say. -/
theorem Line.converse_far {D : Type} (result : Api.Found → Shows → Value) (ctx : Option (Option Id))
    (h : Line.Held D) (key : Id) (carries fits : Bool) {w : Watch D} {far : Far}
    (hk : h.watching key = some w) (writable : w.converses = some false)
    (link : w.link? = some (.far far)) :
    Line.converse result ctx h key false (.ok carries) fits =
      match ctx with
      | some (some _) =>
        if !fits then (.now (.error (ExactJSON.RPC.invalidParams keysTooLong)), h)
        else
          if carries then (.now (.error (Line.full (.far far))), h)
          else (.now (.ok (result .done {})), h)
      | some none => (.now (.ok (result .done {})), h)
      | none => (.now (.error (refused controlAlone)), h) := by
  unfold Line.converse
  rw [hk]
  cases w <;>
    simp only [Watch.converses, Watch.link?, reduceCtorEq, Option.some.injEq] at writable link
  all_goals
    subst writable link
    rfl

/-- **`session/keys` of an attach's conversation, as its call comes to it.** -/
theorem converseKeys_agrees {start : Nat} (ctx : Option (Option Id)) {s : State}
    {h : Line.Held Session.Wire.Decoder} (hold : Holds start s h) (key : Id)
    (strokes : List Stroke) :
    CallAgrees start (converseKeys s ctx key strokes)
      (Line.converse result ctx h key false (Line.strokes strokes) (Line.fitsFar strokes)) := by
  have hw : h.watching key = s.watching key := congrFun hold.watching key
  cases read : Stroke.events? strokes with
  | none =>
    rw [converseKeys_unread read]
    simp only [Line.strokes, read, Line.converse]
    exact .inr ⟨hold, .error _, rfl⟩
  | some
    events =>
    have strokes_eq : Line.strokes strokes = .ok !events.isEmpty := by
      simp only [Line.strokes, read]
    have fits_eq : Line.fitsFar strokes = events.all fun e => Far.fits true (Far.keysLine [e]) := by
      simp only [Line.fitsFar, read, Option.all_some]
    rw [strokes_eq, fits_eq]
    by_cases bridged :
      ∃ w far, s.watching key = some w ∧ w.converses = some false ∧ w.link? = some (.far far)
    · obtain ⟨w, far, hk, writable, link⟩ := bridged
      rw [converseKeys_far read hk writable link,
        Line.converse_far result ctx h key _ _ (hw.trans hk) writable link]
      cases ctx with
      | none => exact .inr ⟨hold, .error _, rfl⟩
      | some asker =>
        cases asker with
        | none =>
          simp only [Option.isSome_none]
          split
          · exact .inr ⟨hold, .ok _ _, rfl⟩
          · exact .inr ⟨hold, .ok _ _, rfl⟩
        | some n =>
          simp only [Option.isSome_some, ↓reduceIte]
          by_cases fit : (events.all fun e => Far.fits true (Far.keysLine [e])) = true
          · rw [ite_eq_left fit, fit]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases none : events = []
            · subst none
              exact .inr ⟨hold, .ok _ _, rfl⟩
            · have carried : (!events.isEmpty) = true := by
                cases events with
                | nil => exact absurd rfl none
                | cons e rest => rfl
              have sent :
                ((Far.groups true events).map fun g => Session.Wire.Msg.keys (g.map .event)) ≠
                  [] := by
                rw [Ne, List.map_eq_nil_iff, Far.groups_eq_nil]
                exact none
              rw [carried]
              simp only [↓reduceIte]
              by_cases room :
                (far.awaiting.map (·.owed)).sum +
                    ((Far.groups true events).map fun g =>
                        Session.Wire.Msg.keys (g.map .event)).length ≤
                  awaitCap
              · refine
                  .inl
                    (.inr
                      ⟨key, n,
                        (Far.groups true events).map fun g => Session.Wire.Msg.keys (g.map .event),
                        .inr ?_⟩)
                simp only [forward, sent, room, ↓reduceIte]
                exact List.mem_singleton.mpr rfl
              · simp only [forward, sent, room, ↓reduceIte, Line.full]
                exact .inr ⟨hold, .error _, rfl⟩
          · have unfit : (events.all fun e => Far.fits true (Far.keysLine [e])) = false := by
              simpa using fit
            rw [ite_eq_right fit, unfit]
            simp only [Bool.not_false, ↓reduceIte]
            exact .inr ⟨hold, .error _, rfl⟩
    · have unbridged :
        ∀ w far,
          s.watching key = some w → w.converses = some false → w.link? = some (.far far) → False :=
        fun w far hk writable link => bridged ⟨w, far, hk, writable, link⟩
      rw [converseKeys_near read unbridged,
        Line.converse_fits result ctx h key false _ _ fun w far hk => unbridged w far (hw ▸ hk)]
      refine converse_agrees ctx hold key false (.inr ⟨_, _, rfl, rfl, ?_⟩)
      rw [Session.Wire.keyFrames_eq_nil]
      cases events with
      | nil => exact iff_of_true rfl rfl
      | cons e rest => exact iff_of_false (List.cons_ne_nil e rest) Bool.noConfusion

/-- A call its method reads, whose params `J.request?` refuses, comes to invalid params. -/
theorem Line.ready_unparsed {D : Type} (J : Json) (ctx : Option (Option Id)) (h : Line.Held D)
    {m : Method} {call : Call} (called : m.call? = some call) {why : String}
    (refused : J.request? call = .error why) :
    Line.ready J ctx h m = (.now (.error (ExactJSON.RPC.invalidParams why)), h) := by
  unfold Line.ready
  split
  all_goals
    first
    | (simp [Method.call?] at called; done)
    | (rw [called]; simp only [refused])

/-- A call its method reads, whose request `J.request?` reads, comes to its request's branch. -/
theorem Line.ready_request {D : Type} (J : Json) (ctx : Option (Option Id)) (h : Line.Held D)
    {m : Method} {call : Call} (called : m.call? = some call) {request : Api.Request}
    {input : List UInt8} (parsed : J.request? call = .ok (request, input)) :
    Line.ready J ctx h m =
      if call.subscribes then
        match ctx with
        | some (some _) => (.now (.ok (J.result .refused {})), h)
        | _ => (.now (.error (refused alone)), h)
      else
        if h.performed < maxAsks then
          (.performs call.method request input, { h with performed := h.performed + 1 })
        else (.now (.error (refused tooMany)), h) := by
  unfold Line.ready
  split
  all_goals
    first
    | (simp [Method.call?] at called; done)
    | (rw [called]; simp only [parsed]; rfl)

/-- A call its method reads, whose params its command line refuses, is refused as invalid params. -/
theorem readyCall_unparsed {ctx : Option (Option Id)} {limit : Nat} {s : State} {m : Method}
    {c : Call} (called : m.call? = some c) {why : String} (refused : c.request? = .error why) :
    readyCall ctx limit s m = (s, [], .now (.error (ExactJSON.RPC.invalidParams why))) := by
  unfold readyCall
  split
  all_goals
    first
    | (simp [Method.call?] at called; done)
    | (rw [called]; simp only [refused])

/-- **A request of a call its method reads, as its call comes to it.** -/
theorem performs_agrees {start : Nat} (ctx : Option (Option Id)) {s : State}
    {h : Line.Held Session.Wire.Decoder} (hold : Holds start s h) {m : Method} {call : Call}
    (called : m.call? = some call) {req : Api.Request} {bytes : List UInt8}
    (parsed : call.request? = .ok (req, bytes)) :
    CallAgrees start (performs s ctx (start + maxAsks) call.method req bytes call.host)
      (Line.ready json ctx h m) := by
  rw [Line.ready_request json ctx h called (show json.request? call = .ok (req, bytes) from parsed)]
  unfold performs
  rw [subscribes_method]
  cases sub : call.subscribes
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases room : h.performed < maxAsks
    · rw [ite_eq_left room,
        ite_eq_left
          (show s.nextTicket < start + maxAsks by
            rw [hold.next]; omega)]
      refine .inr ⟨⟨hold.subscription, hold.watching, ?_⟩, .later _ _ _ _, rfl⟩
      show s.nextTicket + 1 = start + (h.performed + 1)
      rw [hold.next]
      omega
    · rw [ite_eq_right room,
        ite_eq_right
          (show ¬s.nextTicket < start + maxAsks by
            rw [hold.next]; omega)]
      exact .inr ⟨hold, .error _, rfl⟩
  · simp only [↓reduceIte, eq_self]
    cases ctx with
    | none => exact .inr ⟨hold, .error _, rfl⟩
    | some asker =>
      cases asker with
      | none => exact .inr ⟨hold, .error _, rfl⟩
      | some n =>
        dsimp only
        by_cases table : call.method = "sessions/subscribe"
        · rw [ite_eq_left table]
          by_cases fresh : s.subscription = none ∧ (s.watching n).isNone
          · rw [ite_eq_left fresh]
            exact .inl (.inl ⟨n, _, _, _, _, List.mem_singleton.mpr rfl⟩)
          · rw [ite_eq_right fresh]
            exact .inr ⟨hold, .ok _ _, rfl⟩
        · rw [ite_eq_right table]
          by_cases room :
            s.watches.length < maxWatches ∧ s.subscription ≠ some n ∧ (s.watching n).isNone
          · rw [ite_eq_left room]
            exact .inl (.inl ⟨n, _, _, _, _, List.mem_singleton.mpr rfl⟩)
          · rw [ite_eq_right room]
            exact .inr ⟨hold, .ok _ _, rfl⟩

/-- **A call of a ready connection, as it comes to it** (`Line.ready`). -/
theorem ready_agrees {start : Nat} (ctx : Option (Option Id)) {s : State}
    {h : Line.Held Session.Wire.Decoder} (hold : Holds start s h) (m : Method) :
    CallAgrees start (readyCall ctx (start + maxAsks) s m) (Line.ready json ctx h m) := by
  cases called : m.call? with
  | some call =>
    cases parsed : call.request? with
    | error why =>
      rw [readyCall_unparsed called parsed]
      rw [Line.ready_unparsed json ctx h called (show json.request? call = .error why from parsed)]
      exact .inr ⟨hold, .error _, rfl⟩
    | ok request =>
      obtain ⟨req, bytes⟩ := request
      rw [readyCall_call called parsed]
      exact performs_agrees ctx hold called parsed
  | none =>
    cases m
    case «sessions/unsubscribe» key => exact unsubscribe_agrees hold key
    case «session/input» data key => exact converse_agrees ctx hold key false (keys_frames data)
    case «session/keys» strokes key => exact converseKeys_agrees ctx hold key strokes
    case «session/detach» name
      subscription =>
      cases name <;> cases subscription
      · exact .inr ⟨hold, .error _, rfl⟩
      · exact converse_agrees ctx hold _ true (.inr ⟨[], false, rfl, rfl, by simp⟩)
      · simp [Method.call?] at called
      · exact .inr ⟨hold, .error _, rfl⟩
    case «session/resize» cols name rows
      subscription =>
      cases name <;> cases subscription
      · exact .inr ⟨hold, .error _, rfl⟩
      · exact converse_agrees ctx hold _ false (size_frames cols rows)
      · simp [Method.call?] at called
      · exact .inr ⟨hold, .error _, rfl⟩
    case «initialize» => exact .inr ⟨hold, .error _, rfl⟩
    case initialized => exact .inr ⟨hold, .error _, rfl⟩
    all_goals simp [Method.call?] at called

/-- **A call of a line, as it comes to it** (`Line.call`). -/
theorem call_agrees {start : Nat} (ctx : Option (Option Id)) {s : State}
    {h : Line.Held Session.Wire.Decoder} (hold : Holds start s h) {phase : Phase}
    (staged : s.phase = phase) (m : Method) :
    CallAgrees start (handleCall ctx (start + maxAsks) s m) (Line.call json phase ctx h m) := by
  subst staged
  cases greets : m.greets
  · cases ready : s.phase with
    | ready version =>
      rw [handleCall_ready greets ready]
      have model : Line.call json (.ready version) ctx h m = Line.ready json ctx h m := by
        cases m <;> simp only [Method.greets, Bool.true_eq_false] at greets <;> rfl
      rw [model]
      exact ready_agrees ctx hold m
    | fresh =>
      have code : handleCall ctx (start + maxAsks) s m = (s, [], .now (.error notInitialized)) := by
        cases m <;> simp only [Method.greets, Bool.true_eq_false] at greets <;>
          simp only [handleCall, ready]
      have model : Line.call json .fresh ctx h m = (.now (.error notInitialized), h) := by
        cases m <;> simp only [Method.greets, Bool.true_eq_false] at greets <;> rfl
      rw [code, model]
      exact .inr ⟨hold, .error _, rfl⟩
    | negotiated
      version =>
      have code : handleCall ctx (start + maxAsks) s m = (s, [], .now (.error notInitialized)) := by
        cases m <;> simp only [Method.greets, Bool.true_eq_false] at greets <;>
          simp only [handleCall, ready]
      have model :
        Line.call json (.negotiated version) ctx h m = (.now (.error notInitialized), h) := by
        cases m <;> simp only [Method.greets, Bool.true_eq_false] at greets <;> rfl
      rw [code, model]
      exact .inr ⟨hold, .error _, rfl⟩
  · have code : handleCall ctx (start + maxAsks) s m = (s, [], .now (.error (refused alone))) := by
      cases m <;> simp only [Method.greets, Bool.false_eq_true] at greets <;> rfl
    have model : Line.call json s.phase ctx h m = (.now (.error (refused alone)), h) := by
      cases m <;> simp only [Method.greets, Bool.false_eq_true] at greets <;> rfl
    rw [code, model]
    exact .inr ⟨hold, .error _, rfl⟩

/-- **A line's calls, each as it comes to it** (`Line.calls`), unless one opens a subscription or
hands a control on to await. -/
theorem calls_agree {start : Nat} (ctx : Option (Option Id)) (phase : Phase) :
    ∀ (ms : List Method) (s : State) (h : Line.Held Session.Wire.Decoder),
      Holds start s h →
        s.phase = phase →
        Unscoped (handleCalls ctx (start + maxAsks) s ms).2.1 ∨
          AllAgree (handleCalls ctx (start + maxAsks) s ms).2.2 (Line.calls json phase ctx h ms) ∧
            performed (handleCalls ctx (start + maxAsks) s ms).2.1 =
              Line.requests (Line.calls json phase ctx h ms)
  | [], _, _, _, _ => .inr ⟨.nil, rfl⟩
  | m :: ms, s, h, hold, staged => by
    have stage := (handleCall_handled ctx (start + maxAsks) s m).stage
    simp only [handleCalls, Line.calls]
    rcases call_agrees ctx hold staged m with bad | ⟨hold', agree, perf⟩
    · exact .inl (bad.left _)
    · rcases
        calls_agree ctx phase ms _ _ hold'
          (by
            rw [← staged]; exact stage) with
        bad | ⟨agrees, perfs⟩
      · exact .inl (bad.right _)
      · refine .inr ⟨.cons agree agrees, ?_⟩
        rw [performed_append, perf, perfs, ← Line.requests_cons]

theorem AllAgree.streams {slots : List Slot} {models : List Line.Slot}
    (agrees : AllAgree slots models) : slots.any Slot.streams = false := by
  induction agrees with
  | nil => rfl
  | cons head _ ih => cases head <;> simpa [Slot.streams] using ih

/-- A line's answers, each at its call's place, of slots that agree with what the calls come to. -/
theorem answers_agree (results : Nat → Api.Found × Shows) {slots : List Slot}
    {models : List Line.Slot} (agrees : AllAgree slots models) :
    Line.answers result results models (slots.filterMap Slot.ticket?) =
      (slots.map (Slot.settle results)).filterMap Slot.answer? := by
  induction agrees with
  | nil => rfl
  | cons head _ ih =>
    cases head <;>
      simp only [List.filterMap_cons, Slot.ticket?, List.map_cons, Slot.settle, Slot.answer?,
        Line.answers, ih]

/-- The handshake's answer, as its call comes to it (`Line.greet`). -/
theorem greet_agrees (s : State) (asked : Option Id) (m : Method) :
    (greet s asked m).2 =
      Line.greet Terminal.Mediation.versionNumber Linger.Session.Build.number s.phase asked m := by
  cases m
  case «initialize» capabilities info version =>
    cases asked with
    | none => simp only [greet, Line.greet]
    | some id =>
      cases stage : s.stage with
      | fresh =>
        by_cases clean : cleanName info.name = true
        · have named := (cleanName_iff info.name).mp clean
          by_cases spoken : version ∈ versions
          · simp only [greet, Line.greet, State.phase, stage, clean, named, spoken, ↓reduceIte,
              toValue_welcome, welcome]
          · simp only [greet, Line.greet, State.phase, stage, clean, named, spoken, ↓reduceIte]
        · have unnamed : ¬ClientName info.name := fun named => clean ((cleanName_iff _).mpr named)
          simp only [greet, Line.greet, State.phase, stage, clean, unnamed, Bool.false_eq_true,
            ↓reduceIte]
      | negotiated v => simp only [greet, Line.greet, State.phase, stage]
      | ready v => simp only [greet, Line.greet, State.phase, stage]
  case initialized =>
    cases asked with
    | some id => simp only [greet, Line.greet]
    | none =>
      cases stage : s.stage with
      | negotiated v => simp only [greet, Line.greet, State.phase, stage]
      | fresh => simp only [greet, Line.greet, State.phase, stage]
      | ready v => simp only [greet, Line.greet, State.phase, stage]
  all_goals rfl

/-- What a connection does with a line, as what its calls come to: the handshake's call, alone,
answered as `greet` answers it, or the line handled (`handleLine`). -/
theorem received_slots (s : State) (read : Except ExactJSON.ReadError Value) (linger : String)
    (build : Nat) (phase : Phase) (subscription : Option Id)
    (watching : Id → Option (Watch Session.Wire.Decoder)) :
    (∃ asked m,
        step s (.received read) =
            ((greet s asked m).1,
              (respondIn Method.reader read [(greet s asked m).2]).toList.map Effect.respond) ∧
          Line.slots json linger build phase subscription watching read =
            [.now (Line.greet linger build phase asked m)]) ∨
      step s (.received read) = handleLine s read ∧
        Line.slots json linger build phase subscription watching read =
          Line.calls json phase (single read) { subscription, watching, performed := 0 }
            (Calls Method.reader read) := by
  show
    (∃ asked m,
        received s read =
            ((greet s asked m).1,
              (respondIn Method.reader read [(greet s asked m).2]).toList.map Effect.respond) ∧
          _) ∨
      received s read = handleLine s read ∧ _
  unfold received Line.slots
  simp only [json_reader]
  cases hs : single read with
  | none => exact .inr ⟨rfl, rfl⟩
  | some asked =>
    cases hc : Calls Method.reader read with
    | nil => exact .inr ⟨rfl, rfl⟩
    | cons m rest =>
      cases rest with
      | cons m' rest' => exact .inr ⟨rfl, rfl⟩
      | nil =>
        by_cases hg : m.greets = true
        · exact .inl ⟨asked, m, by simp [hg], by simp [hg]⟩
        · exact .inr ⟨by simp [hg], by simp [hg]⟩

/-- A line's effects begin with those of its calls. -/
theorem handleLine_effects (s : State) (read : Except ExactJSON.ReadError Value) :
    ∃ extra,
      (handleLine s read).2 =
        (handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)).2.1 ++
          extra := by
  unfold handleLine
  dsimp only
  split
  · exact ⟨[], (List.append_nil _).symm⟩
  · split
    · exact ⟨[], (List.append_nil _).symm⟩
    · exact ⟨_, rfl⟩

/-- **What a connection does with a line agrees with what its calls come to** (`Line.slots`), when
the line opens no subscription and hands no control on to await: it performs exactly the requests
its calls come to, in order, and gets, once they answered, one at a time in any order, the response
JSON-RPC gives it with each call's answer at its own place (`Line.answers`). -/
theorem responds_line (s : State) (read : Except ExactJSON.ReadError Value)
    (results : Nat → Api.Found × Shows) (order : List Nat)
    (asks :
      ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
        Effect.perform (.stream id) method request input client ∉ (step s (.received read)).2)
    (forwards :
      ∀ (key asker : Id) (messages : List Session.Wire.Msg),
        Effect.relay key (some asker) messages ∉ (step s (.received read)).2 ∧
          Effect.forward key (some asker) messages ∉ (step s (.received read)).2)
    (answering : order.Perm (tickets (step s (.received read)).2)) :
    performed (step s (.received read)).2 =
        Line.requests
          (Line.slots json Terminal.Mediation.versionNumber Linger.Session.Build.number s.phase
            s.subscription s.watching read) ∧
      Responses step s read results order =
        (respondIn Method.reader read
            (Line.answers result results
              (Line.slots json Terminal.Mediation.versionNumber Linger.Session.Build.number s.phase
                s.subscription s.watching read)
              (tickets (step s (.received read)).2))).toList := by
  rcases
    received_slots s read Terminal.Mediation.versionNumber Linger.Session.Build.number s.phase
      s.subscription s.watching with
    ⟨asked, m, hstep, hslots⟩ | ⟨hstep, hslots⟩
  · rw [hslots]
    have nt : tickets (step s (.received read)).2 = [] := by
      rw [hstep]
      exact tickets_respond _
    rw [nt] at answering ⊢
    obtain rfl := List.Perm.eq_nil answering
    refine
      ⟨by
        rw [hstep, performed_respond]; rfl, ?_⟩
    unfold Responses
    rw [List.foldl_nil, hstep]
    show responses _ = _
    rw [responses_respond, greet_agrees]
    rfl
  · have hold :
      Holds s.nextTicket s
        { subscription := s.subscription, watching := s.watching, performed := 0 } :=
      ⟨rfl, rfl, rfl⟩
    rcases calls_agree (single read) s.phase (Calls Method.reader read) s _ hold rfl with bad |
      ⟨agrees, perfs⟩
    · exfalso
      obtain ⟨extra, he⟩ := handleLine_effects s read
      have unscoped : Unscoped (step s (.received read)).2 := by
        rw [hstep, he]
        exact bad.left _
      rcases unscoped with ⟨id, method, request, input, client, held⟩ |
        ⟨key, asker, messages, held | held⟩
      · exact asks id method request input client held
      · exact (forwards key asker messages).1 held
      · exact (forwards key asker messages).2 held
    · rw [hslots]
      have facts :=
        handleCalls_handled (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)
      unfold Responses
      rw [hstep] at answering ⊢
      unfold handleLine at answering ⊢
      generalize handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read) =
        handled at facts agrees perfs answering ⊢
      obtain ⟨s', effects, slots⟩ := handled
      dsimp only at facts agrees perfs answering ⊢
      have st : slots.any Slot.streams = false := AllAgree.streams agrees
      simp only [st, Bool.false_eq_true, ↓reduceIte] at answering ⊢
      cases wt : slots.any Slot.waits
      · simp only [wt, Bool.false_eq_true, ↓reduceIte] at answering ⊢
        have nt :
          tickets
              (effects ++
                (respondIn Method.reader read (slots.filterMap Slot.answer?)).toList.map
                  Effect.respond) =
            [] := by
          rw [tickets_append, tickets_respond, List.append_nil, facts.tickets]
          exact no_tickets slots wt
        rw [nt] at answering ⊢
        obtain rfl := List.Perm.eq_nil answering
        refine ⟨by rw [performed_append, performed_respond, List.append_nil, perfs], ?_⟩
        rw [List.foldl_nil]
        dsimp only
        have answered := answers_agree results agrees
        rw [no_tickets slots wt, settle_quiet results slots wt] at answered
        rw [responses_append, responses_quiet facts.quiet, responses_respond, List.nil_append,
          answered]
      · simp only [wt, ↓reduceIte, eq_self] at answering ⊢
        refine ⟨perfs, ?_⟩
        have ready : ∃ version, s.stage = .ready version := by
          cases hst : s.stage with
          | ready version => exact ⟨version, rfl⟩
          | fresh =>
            obtain ⟨-, all⟩ :=
              facts.unready fun v h => by
                rw [hst] at h; cases h
            exact
              absurd wt
                (by
                  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
                  intro slot held
                  obtain ⟨e, rfl⟩ := all slot held
                  rfl)
          | negotiated
            version =>
            obtain ⟨-, all⟩ :=
              facts.unready fun v h => by
                rw [hst] at h; cases h
            exact
              absurd wt
                (by
                  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
                  intro slot held
                  obtain ⟨e, rfl⟩ := all slot held
                  rfl)
        rw [responses_quiet facts.quiet]
        obtain ⟨version, hv⟩ := ready
        rw [facts.tickets] at answering ⊢
        have more :=
          fold_answers results read s'.pending order
            { s' with pending := { read, slots } :: s'.pending } slots []
            ⟨version, by
              rw [← hv]; exact facts.stage⟩
            rfl answering
            (fun h => by
              subst h
              exact (waits_tickets slots).mp wt (List.Perm.nil_eq answering).symm)
            st
            (by
              rw [facts.range]; exact List.nodup_range')
        rw [more, List.nil_append, answers_agree results agrees]

end Linger.App.Serve
