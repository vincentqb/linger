module

public import Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Frame

/-! # A connection's counts: what an event writes once, performs and answers

An event writes each subject at most once, performs only requests its calls ask for, each at most
once and in their order, and answers only controls the links of distinct watches it names await,
each at most once and oldest first (`EffectsCounted`). A line's calls each write at most one effect
of a subject, the answer of a watch the call ends or a write of a call that is its line's only
message, perform at most the request the call asks for, and answer no control or those the link of
the watch the call ends awaits (`Counted`), and the line is answered once; any other event writes
each subject at most once, of the watch it names, and answers only the controls that watch's link
awaits. It holds at every state, reached or not (`count_step`). -/

namespace Linger.App.Serve

open ExactJSON (Value FromValue)

/-! ## Counting effects -/

/-- A list of at most one element holds it once. -/
theorem nodup_short {α : Type} : ∀ {l : List α}, l.length ≤ 1 → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | _ :: _ :: _, h => by simp at h

/-- The requests effects one after another perform. -/
theorem performed_append (a b : List Effect) : performed (a ++ b) = performed a ++ performed b :=
  List.filterMap_append

/-- The controls effects one after another answer. -/
theorem replies_append (a b : List Effect) : replies (a ++ b) = replies a ++ replies b :=
  List.filterMap_append

/-- A notification is of the subscription its params name. -/
theorem subjects_notify (method : String) (params : Value) :
    [Effect.notify method params].filterMap Effect.subject? =
      [.notification (member? "subscription" params)] := rfl

/-- A notification performs nothing. -/
theorem performed_notify (method : String) (params : Value) :
    performed [Effect.notify method params] = [] := rfl

/-- A notification answers no control. -/
theorem replies_notify (method : String) (params : Value) :
    replies [Effect.notify method params] = [] := rfl

/-- An answer to a subscription's request is of that request. -/
theorem subjects_answer_cons (key : Id) (r : Value) (rest : List Effect) :
    (Effect.answer key r :: rest).filterMap Effect.subject? =
      .answer key :: rest.filterMap Effect.subject? := rfl

/-- An answer to a subscription's request performs nothing. -/
theorem performed_answer_cons (key : Id) (r : Value) (rest : List Effect) :
    performed (Effect.answer key r :: rest) = performed rest := rfl

/-- An answer to a subscription's request answers no control. -/
theorem replies_answer_cons (key : Id) (r : Value) (rest : List Effect) :
    replies (Effect.answer key r :: rest) = replies rest := rfl

/-- Answers of controls are of no subject and perform nothing. -/
theorem replying {effects : List Effect} (h : ∀ e ∈ effects, ∃ n answer, e = .reply n answer) :
    effects.filterMap Effect.subject? = [] ∧ performed effects = [] := by
  refine
    ⟨List.filterMap_eq_nil_iff.mpr fun e held => ?_, List.filterMap_eq_nil_iff.mpr fun e held => ?_⟩
  · obtain ⟨n, a, rfl⟩ := h e held
    rfl
  · obtain ⟨n, a, rfl⟩ := h e held
    rfl

/-- The controls the answers of a list's elements answer, in its order. -/
theorem replies_map {β : Type} (f : β → Id) (g : β → Except ExactJSON.RPC.Error Value) :
    ∀ l : List β, replies (l.map fun b => .reply (f b) (g b)) = l.map f
  | [] => rfl
  | b :: l => by
    have ih := replies_map f g l
    unfold replies at ih ⊢
    rw [List.map_cons, List.filterMap_cons, ih]
    rfl

/-- What a link's end writes is of no subject. -/
theorem settle_subjects (link : Link) : link.settle.filterMap Effect.subject? = [] :=
  (replying fun e held => by
      obtain ⟨n, a, h, -⟩ := settle_awaits link e held
      exact ⟨n, a, h⟩).1

/-- A link's end performs nothing. -/
theorem settle_performed (link : Link) : performed link.settle = [] :=
  (replying fun e held => by
      obtain ⟨n, a, h, -⟩ := settle_awaits link e held
      exact ⟨n, a, h⟩).2

/-- **A link's end answers every control it awaits, oldest first.** -/
theorem replies_settle (link : Link) : replies link.settle = link.awaits := by
  cases link with
  | near pending => exact replies_map _ _ _
  | far bridge => exact replies_map _ _ _

/-- **What a read does to a link's controls**: it relays at most an `info`, to what it reads, it
performs nothing, and it answers the oldest controls the link awaited, in order, leaving it awaiting
the rest. -/
theorem heard_counts (done : Value) (key : Id) (ms : List Session.Wire.Msg) (link : Link) :
    ((link.heard done key ms).2.filterMap Effect.subject? = [] ∨
        (link.heard done key ms).2.filterMap Effect.subject? = [.write key]) ∧
      performed (link.heard done key ms).2 = [] ∧
      replies (link.heard done key ms).2 ++ (link.heard done key ms).1.awaits = link.awaits := by
  cases link with
  | near pending =>
    simp only [Link.heard]
    split
    · split
      · obtain ⟨subjects, quiet⟩ :=
          replying (effects :=
            pending.fenced.map fun control =>
              .reply control.asker
                (Near.answer done pending.answered (Near.tells pending.told ms) control.keys))
            fun e held => by
            obtain ⟨c, -, rfl⟩ := List.mem_map.mp held
            exact ⟨_, _, rfl⟩
        refine ⟨.inr ?_, ?_, ?_⟩
        · rw [List.filterMap_append, subjects]
          rfl
        · rw [performed_append, quiet]
          rfl
        · rw [replies_append, replies_map]
          simp [replies, Link.awaits]
      · obtain ⟨subjects, quiet⟩ :=
          replying (effects :=
            pending.fenced.map fun control =>
              .reply control.asker
                (Near.answer done pending.answered (Near.tells pending.told ms) control.keys))
            fun e held => by
            obtain ⟨c, -, rfl⟩ := List.mem_map.mp held
            exact ⟨_, _, rfl⟩
        refine ⟨.inl subjects, quiet, ?_⟩
        rw [replies_map]
        simp [Link.awaits]
    · split
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact ⟨.inl rfl, rfl, rfl⟩
  | far far => exact ⟨.inl rfl, rfl, rfl⟩

/-- **What a host's answer does to a bridge's controls**: it answers at most the oldest it awaits,
writes nothing of any subject and performs nothing. -/
theorem hear_counts (done : Value) (far : Far) (answer : Except ExactJSON.RPC.Error Value) :
    (Far.hear done far answer).2.filterMap Effect.subject? = [] ∧
      performed (Far.hear done far answer).2 = [] ∧
      (replies (Far.hear done far answer).2).Sublist (Link.far far).awaits := by
  obtain ⟨subjects, quiet⟩ :=
    replying fun e held => by
      obtain ⟨n, a, h, -⟩ := hear_awaits done far answer e held
      exact ⟨n, a, h⟩
  refine ⟨subjects, quiet, ?_⟩
  unfold Far.hear
  split
  · exact List.nil_sublist _
  · rename_i oldest rest same
    split
    · simp [replies, Link.awaits, same]
    · exact List.nil_sublist _

/-! ## A call's counts -/

/-- The request a call asks to perform: its method, its command line's request and its standard
input, when its params read as them (`Call.request?`). -/
def asks (m : Method) : Option (String × Api.Request × List UInt8) :=
  m.call?.bind fun call => (Call.request? call).toOption.map fun r => (call.method, r.1, r.2)

/-- The controls the link of the watch `id` awaits at `s`: none when `s` holds no such watch or the
watch has no link. -/
def awaitsAt (s : State) (id : Id) : List Id :=
  (((s.watching id).bind Watch.link?).map Link.awaits).getD []

/-- The controls a watch's link awaits, of a watch held with that link. -/
theorem awaitsAt_link {s : State} {id : Id} {w : Watch Session.Wire.Decoder} {link : Link}
    (held : s.watching id = some w) (linked : w.link? = some link) :
    awaitsAt s id = link.awaits := by simp [awaitsAt, held, linked]

/-- What a call writes, counted, from a connection at `s` to `s'`, the line holding it as `ctx`
says: at most one effect of a subject (`Effect.subject?`), which answers the request of a watch
held at `s` and not at `s'`, or writes to an attach or a table for a call not in a batch; at most
the request it asks for (`asks`); and the answers of no control, or of every control the link of a
watch it ends, held at `s` and not at `s'`, awaits, oldest first. -/
structure Counted (ctx : Option (Option Id)) (m : Method) (s s' : State) (effects : List Effect) :
    Prop where
  /-- At most one effect is of a subject. -/
  short : (effects.filterMap Effect.subject?).length ≤ 1
  /-- That subject: the answer of a watch held before the call and not after, or a write of a call
  not in a batch. -/
  subjects :
    ∀ x ∈ effects.filterMap Effect.subject?,
      (∃ k, x = .answer k ∧ (s.watching k).isSome ∧ s'.watching k = none) ∨
        ∃ k, x = .write k ∧ ctx ≠ none
  /-- What it performs is at most the request it asks for. -/
  performs : (performed effects).Sublist (asks m).toList
  /-- What it answers of controls. -/
  answers :
    replies effects = [] ∨
      ∃ k,
        m.ends? = some k ∧
          (s.watching k).isSome ∧ s'.watching k = none ∧ replies effects = awaitsAt s k

/-- A call that writes nothing is counted. -/
theorem Counted.quiet {ctx : Option (Option Id)} {m : Method} {s s' : State} :
    Counted ctx m s s' [] :=
  ⟨Nat.zero_le _, (fun _ held => by cases held), List.nil_sublist _, .inl rfl⟩

/-- A call that answers the request of a watch held before it and not after is counted. -/
theorem Counted.answer {ctx : Option (Option Id)} {m : Method} {s s' : State} {key : Id} {r : Value}
    (held : (s.watching key).isSome) (gone : s'.watching key = none) :
    Counted ctx m s s' [.answer key r] :=
  ⟨Nat.le_refl 1, (fun _ sent => .inl ⟨key, List.mem_singleton.mp sent, held, gone⟩),
    List.nil_sublist _, .inl rfl⟩

/-- A call that writes to an attach or a table, not in a batch, is counted. -/
theorem Counted.relay {ctx : Option (Option Id)} {m : Method} {s s' : State} {key : Id}
    {asker : Option Id} {ms : List Session.Wire.Msg} (alone : ctx ≠ none) :
    Counted ctx m s s' [.relay key asker ms] :=
  ⟨Nat.le_refl 1, (fun _ sent => .inr ⟨key, List.mem_singleton.mp sent, alone⟩), List.nil_sublist _,
    .inl rfl⟩

/-- A call that forwards to an attach or a table, not in a batch, is counted. -/
theorem Counted.forward {ctx : Option (Option Id)} {m : Method} {s s' : State} {key : Id}
    {asker : Option Id} {ms : List Session.Wire.Msg} (alone : ctx ≠ none) :
    Counted ctx m s s' [.forward key asker ms] :=
  ⟨Nat.le_refl 1, (fun _ sent => .inr ⟨key, List.mem_singleton.mp sent, alone⟩), List.nil_sublist _,
    .inl rfl⟩

/-- A call that ends a watch held before it and not after, answering every control its link
awaits, is counted. -/
theorem Counted.settle {ctx : Option (Option Id)} {m : Method} {s s' : State} {key : Id}
    {w : Watch Session.Wire.Decoder} {link : Link} (ends : m.ends? = some key)
    (held : s.watching key = some w) (linked : w.link? = some link)
    (gone : s'.watching key = none) : Counted ctx m s s' link.settle :=
  ⟨(by
      rw [settle_subjects]; exact Nat.zero_le _),
    (fun x sent => by
      rw [settle_subjects] at sent; cases sent),
    (by
      rw [settle_performed]; exact List.nil_sublist _),
    .inr
      ⟨key, ends,
        (by
          rw [held]; rfl),
        gone, (by rw [replies_settle, awaitsAt_link held linked])⟩⟩

/-- `sessions/unsubscribe` of a key the call ends, counted. -/
theorem unsubscribe_counted (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (ends : m.ends? = some key) :
    Counted ctx m s (unsubscribe s key).1 (unsubscribe s key).2.1 := by
  unfold unsubscribe
  split
  · dsimp only
    split
    all_goals
      split
      · rename_i heq
        refine Counted.answer ?_ (dropWatch_self _ _)
        rw [heq]
        rfl
      · rename_i heq
        refine Counted.answer ?_ (dropWatch_self _ _)
        rw [heq]
        rfl
      · rename_i heq
        refine Counted.answer ?_ (dropWatch_self _ _)
        rw [heq]
        rfl
      · rename_i w _ _ _ heq
        cases linked : w.link? with
        | none => exact Counted.quiet
        | some link => exact Counted.settle ends heq linked (dropWatch_self _ _)
      · exact Counted.quiet
  · exact Counted.quiet

/-- A control of a writable attach or table of this host's session, counted. -/
theorem fence_counted (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (w : Watch Session.Wire.Decoder) (near : Near) (messages : List Session.Wire.Msg) :
    Counted ctx m s (fence s ctx key w near messages).1 (fence s ctx key w near messages).2.1 := by
  unfold fence
  split
  · split
    · exact Counted.quiet
    · split
      · exact Counted.relay (by simp)
      · exact Counted.quiet
  · exact Counted.relay (by simp)
  · exact Counted.quiet

/-- A control of a writable attach or table over a bridge to a host, counted. -/
theorem forward_counted (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (w : Watch Session.Wire.Decoder) (far : Far) (messages : List Session.Wire.Msg) :
    Counted ctx m s (forward s ctx key w far messages).1
      (forward s ctx key w far messages).2.1 := by
  unfold forward
  split
  · split
    · exact Counted.quiet
    · split
      · exact Counted.forward (by simp)
      · exact Counted.quiet
  · exact Counted.forward (by simp)
  · exact Counted.quiet

/-- A request of an attach's or a table's conversation, of a call that ends the attach or the table
when it detaches, counted. -/
theorem converse_counted (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (detach : Bool) (messages : Except String (List Session.Wire.Msg))
    (ends : detach = true → m.ends? = some key) :
    Counted ctx m s (converse s ctx key detach messages).1
      (converse s ctx key detach messages).2.1 := by
  unfold converse
  cases messages with
  | error why => exact Counted.quiet
  | ok messages =>
    dsimp only
    cases held : s.watching key with
    | none => exact Counted.quiet
    | some w =>
      cases w with
      | attaching r h =>
        dsimp only
        split
        · refine Counted.answer ?_ (dropWatch_self _ _)
          rw [held]
          rfl
        · exact Counted.quiet
      | tabling r h d =>
        dsimp only
        split
        · refine Counted.answer ?_ (dropWatch_self _ _)
          rw [held]
          rfl
        · exact Counted.quiet
      | asked h => exact Counted.quiet
      | screen t l => exact Counted.quiet
      | history p => exact Counted.quiet
      | stream r d p g =>
        dsimp only [Watch.converses, Watch.link?]
        split
        · rename_i detaching
          exact Counted.settle (ends detaching) held rfl (dropWatch_self _ _)
        · split
          · exact Counted.quiet
          · cases g with
            | far far => exact forward_counted ctx m s key _ far messages
            | near near => exact fence_counted ctx m s key _ near messages
      | table r v t l p d g =>
        dsimp only [Watch.converses, Watch.link?]
        split
        · rename_i detaching
          exact Counted.settle (ends detaching) held rfl (dropWatch_self _ _)
        · split
          · exact Counted.quiet
          · cases g with
            | far far => exact forward_counted ctx m s key _ far messages
            | near near => exact fence_counted ctx m s key _ near messages

/-- A call of `session/keys` of an attach or a table, counted. -/
theorem converseKeys_counted (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (strokes : List Stroke) :
    Counted ctx m s (converseKeys s ctx key strokes).1 (converseKeys s ctx key strokes).2.1 := by
  unfold converseKeys
  split
  · exact Counted.quiet
  · split
    · split
      · split
        · split
          · exact forward_counted _ m s key _ _ _
          · split
            · exact Counted.quiet
            · exact Counted.quiet
        · exact Counted.quiet
      · exact converse_counted ctx m s key false _ fun h => by cases h
    · exact converse_counted ctx m s key false _ fun h => by cases h

/-- A call of a method `methods` lists, performed as its command line's request, counted. -/
theorem performs_counted (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State)
    (call : Call) (called : m.call? = some call) (req : Api.Request) (bytes : List UInt8)
    (parsed : Call.request? call = .ok (req, bytes)) (host : Option String) :
    Counted ctx m s (performs s ctx limit call.method req bytes host).1
      (performs s ctx limit call.method req bytes host).2.1 := by
  have asked : asks m = some (call.method, req, bytes) := by
    simp [asks, called, parsed, Except.toOption]
  have one :
    ∀ {s' : State} (asker : Asker) (client : String),
      Counted ctx m s s' [.perform asker call.method req bytes client] :=
    fun asker client =>
    ⟨Nat.zero_le _, (fun x sent => by cases sent),
      (by
        show [(call.method, req, bytes)].Sublist (asks m).toList
        rw [asked]
        exact List.Sublist.refl _),
      .inl rfl⟩
  unfold performs
  split
  · split
    · split
      · split
        · exact one _ _
        · exact Counted.quiet
      · split
        · exact one _ _
        · exact Counted.quiet
    · exact Counted.quiet
  · split
    · exact one _ _
    · exact Counted.quiet

/-- A ready connection's call, counted. -/
theorem readyCall_counted (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method) :
    Counted ctx m s (readyCall ctx limit s m).1 (readyCall ctx limit s m).2.1 := by
  unfold readyCall
  split
  all_goals
    first
    | exact unsubscribe_counted ctx _ s _ rfl
    | exact converse_counted ctx _ s _ false _ fun h => by cases h
    | exact converse_counted ctx _ s _ true _ fun _ => rfl
    | exact converseKeys_counted ctx _ s _ _
    | exact Counted.quiet
    | skip
  split
  · rename_i call called
    split
    · rename_i req bytes parsed
      exact performs_counted ctx limit _ s call called req bytes parsed _
    · exact Counted.quiet
  · exact Counted.quiet

/-- **A call, counted.** -/
theorem handleCall_counted (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method) :
    Counted ctx m s (handleCall ctx limit s m).1 (handleCall ctx limit s m).2.1 := by
  unfold handleCall
  split
  · exact Counted.quiet
  · exact Counted.quiet
  · split
    · exact readyCall_counted ctx limit s _
    · exact Counted.quiet

/-- What a list's elements' images join to, of two functions that agree on its elements. -/
theorem flatMap_agree {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_agree fun b held => h b (List.mem_cons_of_mem _ held)]

/-- The requests calls ask for, of a call and those after it. -/
theorem asks_cons (m : Method) (ms : List Method) :
    (m :: ms).filterMap asks = (asks m).toList ++ ms.filterMap asks := by
  cases h : asks m <;> simp [h]

/-- A line's calls, the first handled, then the rest from the state it leaves. -/
theorem handleCalls_cons (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method)
    (ms : List Method) :
    handleCalls ctx limit s (m :: ms) =
      ((handleCalls ctx limit (handleCall ctx limit s m).1 ms).1,
        (handleCall ctx limit s m).2.1 ++ (handleCalls ctx limit (handleCall ctx limit s m).1 ms).2.1,
        (handleCall ctx limit s m).2.2 :: (handleCalls ctx limit (handleCall ctx limit s m).1 ms).2.2) :=
  rfl

/-- **A batch's calls, counted**: each subject is the answer of a watch held before them and not
after, each once; what they perform is among what they ask for, in order; and the controls they
answer are those the links of distinct watches they end await, each held before them and not after,
oldest first. -/
theorem handleCalls_counted (limit : Nat) :
    ∀ (s : State) (ms : List Method),
      (∀ x ∈ (handleCalls none limit s ms).2.1.filterMap Effect.subject?,
          ∃ k, x = .answer k ∧ (s.watching k).isSome ∧
            (handleCalls none limit s ms).1.watching k = none) ∧
        ((handleCalls none limit s ms).2.1.filterMap Effect.subject?).Nodup ∧
        (performed (handleCalls none limit s ms).2.1).Sublist (ms.filterMap asks) ∧
        ∃ ids : List Id,
          ids.Nodup ∧
            (∀ id ∈ ids,
              (s.watching id).isSome ∧ (handleCalls none limit s ms).1.watching id = none ∧
                ∃ m ∈ ms, m.ends? = some id) ∧
            (replies (handleCalls none limit s ms).2.1).Sublist (ids.flatMap (awaitsAt s))
  | s, [] =>
    ⟨(fun _ held => by cases held), List.nodup_nil, List.nil_sublist _, [], List.nodup_nil,
      (fun _ held => by cases held), List.nil_sublist _⟩
  | s, m :: ms => by
    have first := handleCall_counted none limit s m
    have framed := handleCall_framed none limit s m
    obtain ⟨answers, nodup, performs, ids, idsNodup, held, bound⟩ :=
      handleCalls_counted limit (handleCall none limit s m).1 ms
    obtain ⟨kept, -⟩ := handleCalls_batch limit (handleCall none limit s m).1 ms
    rw [handleCalls_cons]
    dsimp only
    generalize (handleCall none limit s m).1 = s1 at first framed answers nodup performs held bound kept ⊢
    generalize (handleCall none limit s m).2.1 = e1 at first framed ⊢
    generalize (handleCalls none limit s1 ms).1 = s' at answers held kept ⊢
    generalize (handleCalls none limit s1 ms).2.1 = rest at answers nodup performs bound ⊢
    have dropped : ∀ id, s1.watching id = s.watching id ∨ s1.watching id = none := by
      intro id
      rcases framed.kept id with same | ⟨alone, -⟩ | ⟨-, gone⟩ | ⟨-, n, alone⟩
      · exact .inl same
      · cases alone
      · exact .inr gone
      · cases alone
    have later : ∀ id, s1.watching id = none → s'.watching id = none := by
      intro id gone
      rcases kept id with same | ⟨gone', -⟩
      · rw [same, gone]
      · exact gone'
    have back : ∀ id, (s1.watching id).isSome → s1.watching id = s.watching id := by
      intro id some
      rcases dropped id with same | gone
      · exact same
      · rw [gone] at some
        cases some
    have keep : ∀ id, (s1.watching id).isSome → (s.watching id).isSome := by
      intro id was
      rw [← back id was]
      exact was
    have agree : ∀ id, (s1.watching id).isSome → awaitsAt s id = awaitsAt s1 id := by
      intro id was
      unfold awaitsAt
      rw [back id was]
    have firsts :
        ∀ x ∈ e1.filterMap Effect.subject?,
          ∃ k, x = .answer k ∧ (s.watching k).isSome ∧ s1.watching k = none := by
      intro x sent
      rcases first.subjects x sent with answered | ⟨k, -, alone⟩
      · exact answered
      · exact absurd rfl alone
    refine ⟨fun x sent => ?_, ?_, ?_, ?_⟩
    · rw [List.filterMap_append] at sent
      rcases List.mem_append.mp sent with sent | sent
      · obtain ⟨k, rfl, was, gone⟩ := firsts x sent
        exact ⟨k, rfl, was, later k gone⟩
      · obtain ⟨k, rfl, was, gone⟩ := answers x sent
        exact ⟨k, rfl, keep k was, gone⟩
    · rw [List.filterMap_append]
      refine List.nodup_append.mpr ⟨nodup_short first.short, nodup, fun a sent b sent' same => ?_⟩
      obtain ⟨k, rfl, -, gone⟩ := firsts a sent
      obtain ⟨k', rfl, was', -⟩ := answers b sent'
      cases same
      rw [gone] at was'
      cases was'
    · rw [performed_append, asks_cons]
      exact first.performs.append performs
    · rcases first.answers with none | ⟨k, ends, was, gone, replied⟩
      · refine ⟨ids, idsNodup, fun id named => ?_, ?_⟩
        · obtain ⟨was, gone, m', within, ends⟩ := held id named
          exact ⟨keep id was, gone, m', List.mem_cons_of_mem _ within, ends⟩
        · rw [replies_append, none, List.nil_append,
            flatMap_agree (l := ids) (f := awaitsAt s) (g := awaitsAt s1) fun id named =>
              agree id (held id named).1]
          exact bound
      · refine ⟨k :: ids, List.nodup_cons.mpr ⟨fun within => ?_, idsNodup⟩, fun id named => ?_, ?_⟩
        · have still := (held k within).1
          rw [gone] at still
          cases still
        · rcases List.mem_cons.mp named with rfl | named
          · exact ⟨was, later _ gone, m, List.mem_cons_self, ends⟩
          · obtain ⟨was, gone, m', within, ends⟩ := held id named
            exact ⟨keep id was, gone, m', List.mem_cons_of_mem _ within, ends⟩
        · rw [replies_append, replied, List.flatMap_cons,
            flatMap_agree (l := ids) (f := awaitsAt s) (g := awaitsAt s1) fun id named =>
              agree id (held id named).1]
          exact (List.Sublist.refl _).append bound

/-- **A line's calls, counted**: each subject once, none the line's response; what they perform is
among what they ask for, in order; and the controls they answer are those the links of distinct
watches the line names await, oldest first. -/
theorem calls_counted (s : State) (read : Except ExactJSON.ReadError Value) (limit : Nat) :
    ((handleCalls (single read) limit s (Calls Method.reader read)).2.1.filterMap
        Effect.subject?).Nodup ∧
      (∀ x ∈ (handleCalls (single read) limit s (Calls Method.reader read)).2.1.filterMap
          Effect.subject?, x ≠ .response) ∧
      (performed (handleCalls (single read) limit s (Calls Method.reader read)).2.1).Sublist
        ((Calls Method.reader read).filterMap asks) ∧
      ∃ ids : List Id,
        ids.Nodup ∧ (∀ id ∈ ids, Event.Names Method.reader id (.received read)) ∧
          (replies (handleCalls (single read) limit s (Calls Method.reader read)).2.1).Sublist
            (ids.flatMap (awaitsAt s)) := by
  cases hs : single read with
  | none =>
    obtain ⟨answers, nodup, performs, ids, idsNodup, held, bound⟩ :=
      handleCalls_counted limit s (Calls Method.reader read)
    refine ⟨nodup, fun x sent same => ?_, performs, ids, idsNodup, fun id named => ?_, bound⟩
    · obtain ⟨k, rfl, -⟩ := answers x sent
      cases same
    · obtain ⟨-, -, m, within, ends⟩ := held id named
      exact .inr ⟨m, within, .inl ends⟩
  | some asked =>
    obtain ⟨v, method, params, rfl, request⟩ := single_some hs
    have calls := Calls_request Method.reader request
    cases hm : Method.reader.fromValue? (.tableOf [(method, params)]) with
    | error e =>
      rw [hm] at calls
      have none : Calls Method.reader (.ok v) = [] := calls
      rw [none]
      exact ⟨List.nodup_nil, (fun _ held => by cases held), List.nil_sublist _, [], List.nodup_nil,
        (fun _ held => by cases held), List.nil_sublist _⟩
    | ok m =>
      rw [hm] at calls
      have one : Calls Method.reader (.ok v) = [m] := calls
      have within : m ∈ Calls Method.reader (.ok v) := by
        rw [one]
        exact List.mem_singleton_self m
      rw [one]
      have counted := handleCall_counted (some asked) limit s m
      have effects :
          (handleCalls (some asked) limit s [m]).2.1 = (handleCall (some asked) limit s m).2.1 :=
        List.append_nil _
      rw [effects]
      refine ⟨nodup_short counted.short, fun x sent same => ?_, ?_, ?_⟩
      · rcases counted.subjects x sent with ⟨k, rfl, -⟩ | ⟨k, rfl, -⟩ <;> cases same
      · rw [show [m].filterMap asks = (asks m).toList by cases h : asks m <;> simp [h]]
        exact counted.performs
      · rcases counted.answers with none | ⟨k, ends, -, -, replied⟩
        · refine ⟨[], List.nodup_nil, (fun _ held => by cases held), ?_⟩
          rw [none]
          exact List.nil_sublist _
        · refine ⟨[k], nodup_short (Nat.le_refl 1), fun id named => ?_, ?_⟩
          · rw [List.mem_singleton.mp named]
            exact .inr ⟨m, within, .inl ends⟩
          · rw [replied, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact List.Sublist.refl _

/-- A line's handling writes what its calls write, then at most its response. -/
theorem handleLine_effects (s : State) (read : Except ExactJSON.ReadError Value) :
    ∃ r : Option Value,
      (handleLine s read).2 =
        (handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)).2.1 ++
          r.toList.map Effect.respond := by
  unfold handleLine
  dsimp only
  split
  · exact ⟨none, (List.append_nil _).symm⟩
  · split
    · exact ⟨none, (List.append_nil _).symm⟩
    · exact ⟨_, rfl⟩

/-- **A line's counts.** -/
theorem line_counted (s : State) (read : Except ExactJSON.ReadError Value) :
    EffectsCounted Method.reader Call.request? State.watching step s (.received read) := by
  rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
  · rw [EffectsCounted, hstep]
    dsimp only
    generalize respondIn Method.reader read [(greet s asked m).2] = r
    cases r with
    | none =>
      exact ⟨List.nodup_nil, List.nil_sublist _, [], List.nodup_nil, (fun _ held => by cases held),
        List.nil_sublist _⟩
    | some v =>
      exact ⟨nodup_short (Nat.le_refl 1), List.nil_sublist _, [], List.nodup_nil,
        (fun _ held => by cases held), List.nil_sublist _⟩
  · rw [EffectsCounted, hstep]
    obtain ⟨r, written⟩ := handleLine_effects s read
    rw [written]
    obtain ⟨nodup, unanswered, performs, ids, idsNodup, named, bound⟩ :=
      calls_counted s read (s.nextTicket + maxAsks)
    have quiet : performed (r.toList.map Effect.respond) = [] := by cases r <;> rfl
    have still : replies (r.toList.map Effect.respond) = [] := by cases r <;> rfl
    refine ⟨?_, ?_, ids, idsNodup, named, ?_⟩
    · rw [List.filterMap_append]
      cases r with
      | none =>
        rw [show (none : Option Value).toList.map Effect.respond = [] from rfl, List.filterMap_nil,
          List.append_nil]
        exact nodup
      | some v =>
        refine List.nodup_append.mpr ⟨nodup, nodup_short (Nat.le_refl 1), fun a sent b sent' same => ?_⟩
        have response : b = .response := List.mem_singleton.mp sent'
        exact unanswered a sent (same.trans response)
    · rw [performed_append, quiet, List.append_nil]
      exact performs
    · rw [replies_append, still, List.append_nil]
      exact bound

/-! ## Every other event's counts -/

/-- An event whose effects are of distinct subjects, perform nothing and answer at most the controls
the link of one watch it names awaits, oldest first, is counted. -/
theorem counted_one {s : State} {ev : Event} {id : Id} (named : ev.Names Method.reader id)
    (nodup : ((step s ev).2.filterMap Effect.subject?).Nodup)
    (quiet : performed (step s ev).2 = [])
    (bound : (replies (step s ev).2).Sublist (awaitsAt s id)) :
    EffectsCounted Method.reader Call.request? State.watching step s ev := by
  refine ⟨nodup, ?_, [id], nodup_short (Nat.le_refl 1), fun x held => ?_, ?_⟩
  · rw [quiet]
    exact List.nil_sublist _
  · rw [List.mem_singleton.mp held]
    exact named
  · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact bound

/-- An event that writes at most one effect, an answer to a request or a notification, is counted.
-/
theorem counted_short {s : State} {ev : Event} (short : (step s ev).2.length ≤ 1)
    (told :
      ∀ e ∈ (step s ev).2, (∃ id r, e = .answer id r) ∨ ∃ method params, e = .notify method params) :
    EffectsCounted Method.reader Call.request? State.watching step s ev := by
  have quiet : performed (step s ev).2 = [] :=
    List.filterMap_eq_nil_iff.mpr fun e held => by
      rcases told e held with ⟨id, r, rfl⟩ | ⟨method, params, rfl⟩ <;> rfl
  have still : replies (step s ev).2 = [] :=
    List.filterMap_eq_nil_iff.mpr fun e held => by
      rcases told e held with ⟨id, r, rfl⟩ | ⟨method, params, rfl⟩ <;> rfl
  refine ⟨nodup_short (Nat.le_trans (List.length_filterMap_le _ _) short), ?_, [], List.nodup_nil,
    (fun _ held => by cases held), ?_⟩
  · rw [quiet]
    exact List.nil_sublist _
  · rw [still]
    exact List.nil_sublist _

/-- Effects that are responses each are of the response. -/
theorem subjects_responds :
    ∀ effects : List Effect, (∀ e ∈ effects, ∃ r, e = .respond r) →
      effects.filterMap Effect.subject? = (responses effects).map fun _ => Effect.Subject.response
  | [], _ => rfl
  | e :: effects, h => by
    obtain ⟨r, rfl⟩ := h e List.mem_cons_self
    have rest := subjects_responds effects fun e held => h e (List.mem_cons_of_mem _ held)
    simp only [List.filterMap_cons, Effect.subject?, responses] at rest ⊢
    rw [rest]
    rfl

/-- The input's end writes nothing. -/
theorem ended_counted (s : State) :
    EffectsCounted Method.reader Call.request? State.watching step s .ended :=
  counted_short (by simp [step]) fun e held => by
    simp only [step] at held
    cases held

/-- A request's answer, counted: at most one response, or the answer to a subscription's request. -/
theorem answered_counted (s : State) (asker : Asker) (found : Api.Found) (shows : Shows) :
    EffectsCounted Method.reader Call.request? State.watching step s
      (.answered asker found shows) := by
  cases asker with
  | call t =>
    have responds := call_effects s t found shows
    have quiet : performed (step s (.answered (.call t) found shows)).2 = [] :=
      List.filterMap_eq_nil_iff.mpr fun e held => by
        obtain ⟨r, rfl, -⟩ := responds e held
        rfl
    have still : replies (step s (.answered (.call t) found shows)).2 = [] :=
      List.filterMap_eq_nil_iff.mpr fun e held => by
        obtain ⟨r, rfl, -⟩ := responds e held
        rfl
    refine ⟨?_, ?_, [], List.nodup_nil, (fun _ held => by cases held), ?_⟩
    · rw [subjects_responds _ fun e held => (responds e held).imp fun r h => h.1]
      exact nodup_short (by rw [List.length_map]; exact step_responds s _)
    · rw [quiet]
      exact List.nil_sublist _
    · rw [still]
      exact List.nil_sublist _
  | stream id =>
    refine counted_short ?_ fun e held => ?_
    · simp only [step]
      split
      · split <;> simp
      · simp
    · simp only [step] at held
      split at held
      · split at held
        · rw [List.mem_singleton.mp held]
          exact .inl ⟨_, _, rfl⟩
        · cases held
      · cases held

/-- A listing's opening writes nothing. -/
theorem opened_counted (s : State) (id : Id) (rows : List Record) :
    EffectsCounted Method.reader Call.request? State.watching step s (.opened id rows) := by
  refine counted_short ?_ fun e held => ?_
  · simp only [step]
    split
    · split <;> simp
    · simp
  · simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held

/-- A later listing writes nothing. -/
theorem sampled_counted (s : State) (rows : List Record) :
    EffectsCounted Method.reader Call.request? State.watching step s (.sampled rows) := by
  refine counted_short ?_ fun e held => ?_
  · simp only [step]
    split
    · split <;> simp
    · simp
  · simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held

/-- The writer's being free writes at most `sessions/changed`. -/
theorem writable_counted (s : State) :
    EffectsCounted Method.reader Call.request? State.watching step s .writable := by
  refine counted_short ?_ fun e held => ?_
  · simp only [step]
    split
    · split <;> simp
    · simp
  · simp only [step] at held
    split at held
    · split at held
      · cases held
      · rw [List.mem_singleton.mp held]
        exact .inr ⟨_, _, rfl⟩
    · cases held

/-- A clock's tick writes at most that the connection still works on its requests, a
notification of no subscription. -/
theorem ticked_counted (s : State) :
    EffectsCounted Method.reader Call.request? State.watching step s .ticked := by
  refine counted_short ?_ fun e held => ?_
  · simp only [step]
    split
    · split <;> simp
    · simp
  · obtain rfl := step_ticked_mem held
    exact .inr ⟨_, _, rfl⟩

/-- A watch's look writes at most the answer to its request. -/
theorem watched_counted (s : State) (id : Id) (screen : Screen) (left : Log Line) :
    EffectsCounted Method.reader Call.request? State.watching step s (.watched id screen left) := by
  refine counted_short ?_ fun e held => ?_
  · show (watched s id screen left).2.length ≤ 1
    unfold watched
    split <;> simp
  · change e ∈ (watched s id screen left).2 at held
    unfold watched at held
    split at held
    all_goals
      first
      | (cases held; done)
      | (rw [List.mem_singleton.mp held]; exact .inl ⟨_, _, rfl⟩)

/-- A table's look writes at most the answer to its request. -/
theorem tabled_counted (s : State) (id : Id) (look : Table.Look) :
    EffectsCounted Method.reader Call.request? State.watching step s (.tabled id look) := by
  refine counted_short ?_ fun e held => ?_
  · show (tabled s id look).2.length ≤ 1
    unfold tabled
    split <;> simp
  · change e ∈ (tabled s id look).2 at held
    unfold tabled at held
    split at held
    all_goals
      first
      | (cases held; done)
      | (rw [List.mem_singleton.mp held]; exact .inl ⟨_, _, rfl⟩)

/-- A free writer's update of a watch writes at most that update. -/
theorem flush_counted (s : State) (id : Id) :
    EffectsCounted Method.reader Call.request? State.watching step s (.flush id) := by
  refine counted_short ?_ fun e held => ?_
  · show (flushed s id).2.length ≤ 1
    unfold flushed
    split
    all_goals
      first
      | simp; done
      | (split <;> simp)
  · change e ∈ (flushed s id).2 at held
    unfold flushed at held
    split at held
    all_goals
      first
      | (cases held; done)
      | (split at held
         · cases held
         · rw [List.mem_singleton.mp held]
           exact .inr ⟨_, _, rfl⟩)

/-- A watch's end writes the answer to its request, or its last update after the answers of every
control its link awaits, oldest first. -/
theorem unwatched_counted (s : State) (id : Id) (found : Api.Found) (said : Log String) :
    EffectsCounted Method.reader Call.request? State.watching step s
      (.unwatched id found said) := by
  have facts :
      ((unwatched s id found said).2.filterMap Effect.subject?).Nodup ∧
        performed (unwatched s id found said).2 = [] ∧
        (replies (unwatched s id found said).2).Sublist (awaitsAt s id) := by
    unfold unwatched
    split
    all_goals
      first
      | exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
      | exact ⟨nodup_short (Nat.le_refl 1), rfl, List.nil_sublist _⟩
      | ( rename_i hw
          refine ⟨?_, ?_, ?_⟩
          · rw [List.filterMap_append, settle_subjects, subjects_notify, List.nil_append]
            exact nodup_short (Nat.le_refl 1)
          · rw [performed_append, settle_performed, performed_notify, List.append_nil]
          · rw [replies_append, replies_settle, replies_notify, List.append_nil,
              awaitsAt_link hw rfl]
            exact List.Sublist.refl _)
  exact counted_one rfl facts.1 facts.2.1 facts.2.2

/-- What a read of an attach's connection writes: its stream's update, after the answers of the
controls its link awaited, oldest first, and an `info` relayed to it, each once. -/
theorem streamed_counts (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) :
    ((streamed s id readOnly link dec pending bytes said).2.filterMap Effect.subject?).Nodup ∧
      (∀ x ∈ (streamed s id readOnly link dec pending bytes said).2.filterMap Effect.subject?,
        ∀ k, x ≠ .answer k) ∧
      performed (streamed s id readOnly link dec pending bytes said).2 = [] ∧
      (replies (streamed s id readOnly link dec pending bytes said).2).Sublist link.awaits := by
  simp only [streamed]
  split
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.filterMap_append, settle_subjects, subjects_notify, List.nil_append]
      exact nodup_short (Nat.le_refl 1)
    · intro x sent k same
      rw [List.filterMap_append, settle_subjects, subjects_notify, List.nil_append] at sent
      rw [List.mem_singleton.mp sent] at same
      cases same
    · rw [performed_append, settle_performed, performed_notify, List.append_nil]
    · rw [replies_append, replies_settle, replies_notify, List.append_nil]
      exact List.Sublist.refl _
  · obtain ⟨subjects, quiet, answered⟩ :=
      heard_counts (result .done {}) id ((dec.feed bytes).2) link
    generalize link.heard (result .done {}) id (dec.feed bytes).2 = heard at subjects quiet answered ⊢
    obtain ⟨link', written⟩ := heard
    dsimp only at subjects quiet answered ⊢
    have shape : ∀ x ∈ written.filterMap Effect.subject?, x = .write id := by
      intro x sent
      rcases subjects with h | h
      · rw [h] at sent
        cases sent
      · rw [h] at sent
        exact List.mem_singleton.mp sent
    have short : (written.filterMap Effect.subject?).Nodup := by
      rcases subjects with h | h <;> rw [h]
      · exact List.nodup_nil
      · exact nodup_short (Nat.le_refl 1)
    split
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.filterMap_append, List.filterMap_append, settle_subjects, List.append_nil,
          subjects_notify]
        refine List.nodup_append.mpr ⟨short, nodup_short (Nat.le_refl 1), fun a sent b sent' same => ?_⟩
        rw [shape a sent, List.mem_singleton.mp sent'] at same
        cases same
      · intro x sent k same
        rw [List.filterMap_append, List.filterMap_append, settle_subjects, List.append_nil,
          subjects_notify] at sent
        rcases List.mem_append.mp sent with sent | sent
        · rw [shape x sent] at same
          cases same
        · rw [List.mem_singleton.mp sent] at same
          cases same
      · rw [performed_append, performed_append, settle_performed, quiet, performed_notify,
          List.append_nil, List.append_nil]
      · rw [replies_append, replies_append, replies_settle, replies_notify, List.append_nil,
          answered]
        exact List.Sublist.refl _
    · refine ⟨short, fun x sent k same => ?_, quiet, ?_⟩
      · rw [shape x sent] at same
        cases same
      · rw [← answered]
        exact List.sublist_append_left _ _

/-- A read of an attach's or a table's connection, counted. -/
theorem read_counted (s : State) (id : Id) (bytes : List UInt8) (said : Log String) :
    EffectsCounted Method.reader Call.request? State.watching step s (.read id bytes said) := by
  have facts :
      ((readAttach s id bytes said).2.filterMap Effect.subject?).Nodup ∧
        performed (readAttach s id bytes said).2 = [] ∧
        (replies (readAttach s id bytes said).2).Sublist (awaitsAt s id) := by
    unfold readAttach
    split
    · rename_i readOnly host _ hw
      obtain ⟨nodup, unanswered, quiet, bound⟩ :=
        streamed_counts s id readOnly (Link.fresh host) {} [] bytes said
      rw [fresh_awaits] at bound
      refine ⟨?_, ?_, ?_⟩
      · rw [subjects_answer_cons]
        exact List.nodup_cons.mpr ⟨fun within => unanswered _ within id rfl, nodup⟩
      · rw [performed_answer_cons]
        exact quiet
      · rw [replies_answer_cons, List.eq_nil_of_sublist_nil bound]
        exact List.nil_sublist _
    · rename_i readOnly dec pending link _ hw
      obtain ⟨nodup, -, quiet, bound⟩ := streamed_counts s id readOnly link dec pending bytes said
      refine ⟨nodup, quiet, ?_⟩
      rw [awaitsAt_link hw rfl]
      exact bound
    · exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
    · rename_i readOnly version told latest pending dec link _ hw
      split
      · rw [settle_subjects, settle_performed, replies_settle, awaitsAt_link hw rfl]
        exact ⟨List.nodup_nil, rfl, List.Sublist.refl _⟩
      · obtain ⟨subjects, quiet, answered⟩ :=
          heard_counts (result .done {}) id ((dec.feed bytes).2) link
        refine ⟨?_, quiet, ?_⟩
        · rcases subjects with h | h <;> rw [h]
          · exact List.nodup_nil
          · exact nodup_short (Nat.le_refl 1)
        · rw [awaitsAt_link hw rfl, ← answered]
          exact List.sublist_append_left _ _
    · exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
  exact counted_one rfl facts.1 facts.2.1 facts.2.2

/-- A parting writes at most the answer to a table's request, or the answers of every control the
link awaits, oldest first. -/
theorem parted_counted (s : State) (id : Id) (last : Option Table.Look) :
    EffectsCounted Method.reader Call.request? State.watching step s (.parted id last) := by
  have facts :
      ((parted s id last).2.filterMap Effect.subject?).Nodup ∧
        performed (parted s id last).2 = [] ∧
        (replies (parted s id last).2).Sublist (awaitsAt s id) := by
    unfold parted
    split
    · split
      · exact ⟨nodup_short (Nat.le_refl 1), rfl, List.nil_sublist _⟩
      · exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
    · rename_i hw
      split
      all_goals
        rw [settle_subjects, settle_performed, replies_settle, awaitsAt_link hw rfl]
        exact ⟨List.nodup_nil, rfl, List.Sublist.refl _⟩
    · exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
    · rename_i hw
      rw [settle_subjects, settle_performed, replies_settle, awaitsAt_link hw rfl]
      exact ⟨List.nodup_nil, rfl, List.Sublist.refl _⟩
    · exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
  exact counted_one rfl facts.1 facts.2.1 facts.2.2

/-- A host's answer writes at most the answer of the oldest control its bridge awaits. -/
theorem replied_counted (s : State) (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    EffectsCounted Method.reader Call.request? State.watching step s (.replied id answer) := by
  have facts :
      ((replied s id answer).2.filterMap Effect.subject?).Nodup ∧
        performed (replied s id answer).2 = [] ∧
        (replies (replied s id answer).2).Sublist (awaitsAt s id) := by
    unfold replied
    split
    · rename_i w _ hw
      split
      · rename_i far bridged
        obtain ⟨subjects, quiet, bound⟩ := hear_counts (result .done {}) far answer
        rw [subjects, quiet, awaitsAt_link hw (far?_link bridged)]
        exact ⟨List.nodup_nil, rfl, bound⟩
      · exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
    · exact ⟨List.nodup_nil, rfl, List.nil_sublist _⟩
  exact counted_one rfl facts.1 facts.2.1 facts.2.2

/-- **linger's connection writes each subject at most once, performs only what its calls ask for,
each at most once and in order, and answers only the controls the watches an event names await,
each at most once and oldest first**, at every state. -/
theorem count_step (s : State) (ev : Event) :
    EffectsCounted Method.reader Call.request? State.watching step s ev := by
  cases ev with
  | received read => exact line_counted s read
  | ended => exact ended_counted s
  | answered asker found shows => exact answered_counted s asker found shows
  | opened id rows => exact opened_counted s id rows
  | sampled rows => exact sampled_counted s rows
  | writable => exact writable_counted s
  | watched id screen left => exact watched_counted s id screen left
  | tabled id look => exact tabled_counted s id look
  | flush id => exact flush_counted s id
  | unwatched id found said => exact unwatched_counted s id found said
  | read id bytes said => exact read_counted s id bytes said
  | parted id last => exact parted_counted s id last
  | replied id answer => exact replied_counted s id answer
  | ticked => exact ticked_counted s

/-- **linger's connection meets the effects' counts** at every state it holds. -/
theorem count_reached :
    Reached State.init step fun s =>
      ∀ ev, EffectsCounted Method.reader Call.request? State.watching step s ev :=
  fun _ ev => count_step _ ev

end Linger.App.Serve
