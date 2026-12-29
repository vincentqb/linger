module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Screen
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Json
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches
import all Linger.App.Proofs.Subscriptions.Tables
import all Linger.App.Proofs.Table

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

theorem occasion?_typing (n key : Id) (data : String) :
    (typing n key data).occasion? = some (.input, key) := by
  simp only [typing, Event.occasion?, Watch.Occasion.control?, (typing_line n key data).1]
  simp [Keys.json, member?_tableOf, List.lookup, Id.of_value]

theorem occasion?_sizing (n key : Id) (cols rows : Nat) :
    (sizing n key cols rows).occasion? = some (.resize, key) := by
  simp only [sizing, Event.occasion?, Watch.Occasion.control?, (sizing_line n key cols rows).1]
  simp [Sized.json, member?_tableOf, List.lookup, Id.of_value]

theorem isOn_request (o : Watch.Occasion) {v : Value} {asked : Option Id} {method : String}
    {params : Value} (h : ExactJSON.RPC.request? v = some (asked, method, params))
    (input : method ≠ "session/input") (resize : method ≠ "session/resize") :
    Event.isOn o (.received (.ok v)) = false := by
  have unread : Watch.Occasion.control? v = none := by
    simp only [Watch.Occasion.control?, h]
    split
    · simp only [input, resize, ↓reduceIte]
    · rfl
  simp only [Event.isOn, Event.occasion?, unread]

theorem cleanHandshake_avoids (o : Watch.Occasion) :
    cleanHandshake.all (fun ev => !Event.isOn o ev) = true := by
  simp only [cleanHandshake, List.all_cons, List.all_nil,
    isOn_request o (request?_initialize (.integer 1) _) (by simp) (by simp),
    isOn_request o request?_initialized (by simp) (by simp), Bool.not_false, Bool.and_true]

theorem tableLine_isOn (o : Watch.Occasion) : Event.isOn o tableLine = false :=
  isOn_request o (request?_request (.integer 2) "session/table" _) (by simp) (by simp)

theorem attachLine_isOn (o : Watch.Occasion) : Event.isOn o attachLine = false :=
  isOn_request o (request?_request (.integer 2) "session/attach" _) (by simp) (by simp)

theorem unsizable_zero : ¬Sizable 0 1 := by
  unfold Sizable; decide

theorem inputs_ne_nil {chunks : List (List UInt8)} {b : UInt8} {bytes : List UInt8}
    (flat : chunks.flatten = b :: bytes) : chunks.map Handed.type ≠ [] := by
  cases chunks with
  | nil => simp at flat
  | cons chunk chunks => simp

theorem partedEnds_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn .parting = false) : partedEnds step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

theorem targetSession_ah : targetSession "a@h" = "a" := by
  unfold targetSession String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

theorem hostless_handshake (a : Watch.Opener) :
    reach State.init (hostless a step) cleanHandshake = reach State.init step cleanHandshake := by
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [hostless, request?_initialize]
    cases a <;> simp [Watch.Opener.method]
  · simp only [hostless, request?_initialized]

theorem hostlessParams_ah :
    hostlessParams (.tableOf [("name", .string "a@h")]) = .tableOf [("name", .string "a")] := by
  rw [tableOf_one "name" (.string "a@h")]
  simp only [hostlessParams, ExactJSON.Members.toList, List.map_cons, List.map_nil,
    targetSession_ah]

theorem hostless_tabling (s : State) :
    hostless .table step s
        (.received (.ok (request (.integer 2) "session/table" (Tabling.json ⟨"a@h", none⟩)))) =
      step s tableLine := by
  have params : Tabling.json ⟨"a@h", none⟩ = .tableOf [("name", .string "a@h")] := rfl
  rw [params]
  simp only [hostless, request?_request, Watch.Opener.method, ↓reduceIte, hostlessParams_ah]
  rfl

theorem hostless_attaching (s : State) :
    hostless .attach step s
        (.received
          (.ok (request (.integer 2) "session/attach" (Attaching.json ⟨none, "a@h", none⟩)))) =
      step s attachLine := by
  have params : Attaching.json ⟨none, "a@h", none⟩ = .tableOf [("name", .string "a@h")] := rfl
  rw [params]
  simp only [hostless, request?_request, Watch.Opener.method, ↓reduceIte, hostlessParams_ah]
  rfl

theorem detachKept_asked {σ : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (id : Id) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (other : ∀ key, m ≠ .«session/detach» none (some key)) :
    detachKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [detachKept, asked, read]
  cases m with
  | «session/detach» name? subscription? =>
    cases name? with
    | none =>
      cases subscription? with
      | none => rfl
      | some key => exact absurd rfl (other key)
    | some name => rfl
  | _ => rfl

theorem detachKept_notified {σ : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (method : String) (params : Value)
    (asked : ExactJSON.RPC.request? v = some (none, method, params)) :
    detachKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [detachKept, asked]

theorem detachKept_attach :
    reach State.init (detachKept Method.reader State.watching step)
        (cleanHandshake ++ [attachLine]) =
      reach State.init step (cleanHandshake ++ [attachLine]) := by
  have read :
    Method.reader.fromValue? (.tableOf [("session/attach", .tableOf [("name", .string "a")])]) =
      .ok (.«session/attach» none "a" none) :=
    Method.reader_json (.«session/attach» none "a" none)
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, attachLine, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact
      congrArg Prod.fst
        (detachKept_asked _ _ _ s _ _ _ _ _ (request?_initialize _ _) (read_initialize _) fun _ e =>
          by cases e)
  · exact congrArg Prod.fst (detachKept_notified _ _ _ s _ _ _ request?_initialized)
  · exact
      congrArg Prod.fst
        (detachKept_asked _ _ _ s _ _ _ _ _ (request?_request _ _ _) read fun _ e => by cases e)

theorem detachKept_held {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (n key : Id) (held : (watching s key).isSome) :
    (detachKept Method.reader watching step s (detaching n key)).1 = s := by
  simp only [detaching, detachKept, (detaching_line n key).1, (detaching_line n key).2, held,
    ↓reduceIte]

theorem unsubscribeKept_asked {σ : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (id : Id) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (other : ∀ key, m ≠ .«sessions/unsubscribe» key) :
    unsubscribeKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [unsubscribeKept, asked, read]
  cases m with
  | «sessions/unsubscribe» key => exact absurd rfl (other key)
  | _ => rfl

theorem unsubscribeKept_notified {σ : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (method : String) (params : Value)
    (asked : ExactJSON.RPC.request? v = some (none, method, params)) :
    unsubscribeKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [unsubscribeKept, asked]

theorem unsubscribeKept_attach :
    reach State.init (unsubscribeKept Method.reader State.watching step)
        (cleanHandshake ++ [attachLine]) =
      reach State.init step (cleanHandshake ++ [attachLine]) := by
  have read :
    Method.reader.fromValue? (.tableOf [("session/attach", .tableOf [("name", .string "a")])]) =
      .ok (.«session/attach» none "a" none) :=
    Method.reader_json (.«session/attach» none "a" none)
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, attachLine, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact
      congrArg Prod.fst
        (unsubscribeKept_asked _ _ _ s _ _ _ _ _ (request?_initialize _ _) (read_initialize _)
          fun _ e => by cases e)
  · exact congrArg Prod.fst (unsubscribeKept_notified _ _ _ s _ _ _ request?_initialized)
  · exact
      congrArg Prod.fst
        (unsubscribeKept_asked _ _ _ s _ _ _ _ _ (request?_request _ _ _) read fun _ e => by
          cases e)

theorem unsubscribeKept_held {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (n key : Id) (held : (watching s key).isSome) :
    (unsubscribeKept Method.reader watching step s (unsubscribingFrom n key)).1 = s := by
  simp only [unsubscribingFrom, unsubscribeKept, (unsubscribing_line n key).1,
    (unsubscribing_line n key).2, held, ↓reduceIte]

def halfPixel : Stroke := .mouse "press" none "left" 0 none 0 none (some 0) none

theorem halfPixel_unread : Stroke.events? [halfPixel] = none := by
  simp [Stroke.events?, Stroke.event?, Stroke.pixels?, halfPixel]

theorem keysTyped_other {σ : Type} (reader : ExactJSON.FromValue Method)
    (step : σ → Event → σ × List Effect) (s : σ) (v : Value) {asked : Option Id} {method : String}
    {params : Value} (got : ExactJSON.RPC.request? v = some (asked, method, params))
    (other : method ≠ "session/keys") :
    keysTyped reader step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [keysTyped, got]
  split
  · simp_all
  · rfl

theorem keysTyped_typing {σ : Type} (reader : ExactJSON.FromValue Method)
    (step : σ → Event → σ × List Effect) (s : σ) (n key : Id) (data : String) :
    keysTyped reader step s (typing n key data) = step s (typing n key data) :=
  keysTyped_other reader step s _ (typing_line n key data).1 (by decide)

theorem keysTyped_unread {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (n key : Id)
    (strokes : List Stroke) (unread : Stroke.events? strokes = none) :
    keysTyped Method.reader step s (keying n key strokes) = step s (typing n key "") := by
  simp only [keying, keysTyped, (keying_line n key strokes).1, (keying_line n key strokes).2,
    unread, Option.getD_none, List.flatMap_nil]
  rfl

theorem keysTyped_handshake :
    reach State.init (keysTyped Method.reader step) cleanHandshake =
      reach State.init step cleanHandshake := by
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact congrArg Prod.fst (keysTyped_other _ _ s _ (request?_initialize _ _) (by decide))
  · exact congrArg Prod.fst (keysTyped_other _ _ s _ request?_initialized (by decide))

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

theorem SubscriptionsExact.rejects_keepsOn_input_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .input .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .input .table State.watching step) (g := step) _
      (Event.isOn .input) (keepsOn_off .input .table State.watching step) _
      (by
        simp only [List.all_append, cleanHandshake_avoids, List.all_cons, List.all_nil,
          tableLine_isOn, Bool.not_false, Bool.true_and, Bool.and_true]
        rfl),
    reach_tabled] at held
  obtain ⟨chunks, flat, one, forwards, -⟩ :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3)
              (Base64.encode [97]) [97] 1 1 (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).1
          (Base64.decode_encode [97])).1
      (.table false 0 none blankGrid {} {}) {} rfl rfl rfl
  have kept :=
    (forwards.2.1 (inputs_ne_nil flat) (by simpa using Nat.le_trans (one rfl) (by decide))).2
  simp [keepsOn, occasion?_typing, State.watching, Watch.kind, Watch.withLink] at kept

theorem SubscriptionsExact.rejects_mutesOn_input_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .input .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .input .stream State.watching step) (g := step) _
      (mutesOn_state .input .stream State.watching step) _,
    reach_stream] at held
  obtain ⟨chunks, flat, one, forwards, -⟩ :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3)
              (Base64.encode [97]) [97] 1 1 (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).1
          (Base64.decode_encode [97])).1
      (.stream false [] {}) {} rfl rfl rfl
  have sent :=
    (forwards.2.1 (inputs_ne_nil flat) (by simpa using Nat.le_trans (one rfl) (by decide))).1
  simp [mutesOn, occasion?_typing, State.watching, Watch.kind] at sent

theorem SubscriptionsExact.rejects_mutesOn_input_attaching :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .input .attaching impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .input .attaching State.watching step) (g := step) _
      (mutesOn_state .input .attaching State.watching step) _,
    reach_attach] at held
  have refused :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
              (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).1
          (by simp [Base64.decode])).2.2
      rfl
  simp [mutesOn, occasion?_typing, State.watching, Watch.kind] at refused

theorem SubscriptionsExact.rejects_keepsOn_resize_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .resize .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .resize .table State.watching step) (g := step) _
      (Event.isOn .resize) (keepsOn_off .resize .table State.watching step) _
      (by
        simp only [List.all_append, cleanHandshake_avoids, List.all_cons, List.all_nil,
          tableLine_isOn, Bool.not_false, Bool.true_and, Bool.and_true]
        rfl),
    reach_tabled] at held
  have kept :=
    (((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
                    (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
                sizable_one).1
            (.table false 0 none blankGrid {} {}) {} rfl rfl rfl).1.1
        (List.cons_ne_nil _ _) (by decide)).2
  simp [keepsOn, occasion?_sizing, State.watching, Watch.kind, Watch.withLink] at kept

theorem SubscriptionsExact.rejects_mutesOn_resize_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .resize .table State.watching step) (g := step) _
      (mutesOn_state .resize .table State.watching step) _,
    reach_tabled] at held
  have sent :=
    (((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
                    (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
                sizable_one).1
            (.table false 0 none blankGrid {} {}) {} rfl rfl rfl).1.1
        (List.cons_ne_nil _ _) (by decide)).1
  simp [mutesOn, occasion?_sizing, State.watching, Watch.kind] at sent

theorem SubscriptionsExact.rejects_keepsOn_resize_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .resize .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .resize .stream State.watching step) (g := step) _
      (Event.isOn .resize) (keepsOn_off .resize .stream State.watching step) _
      (by
        simp only [List.all_append, cleanHandshake_avoids, List.all_cons, List.all_nil,
          attachLine_isOn, Bool.not_false, Bool.true_and, Bool.and_true]
        rfl),
    reach_stream] at held
  have kept :=
    (((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
                    (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
                sizable_one).1
            (.stream false [] {}) {} rfl rfl rfl).1.1
        (List.cons_ne_nil _ _) (by decide)).2
  simp [keepsOn, occasion?_sizing, State.watching, Watch.kind, Watch.withLink] at kept

theorem SubscriptionsExact.rejects_mutesOn_resize_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .resize .stream State.watching step) (g := step) _
      (mutesOn_state .resize .stream State.watching step) _,
    reach_stream] at held
  have sent :=
    (((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
                    (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
                sizable_one).1
            (.stream false [] {}) {} rfl rfl rfl).1.1
        (List.cons_ne_nil _ _) (by decide)).1
  simp [mutesOn, occasion?_sizing, State.watching, Watch.kind] at sent

theorem SubscriptionsExact.rejects_answersOn_resize_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersOn .resize .stream impl json.result) json C Sc R colCount utf8s trim
        P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) []])
  simp only [Machine.answersOn, impl] at held
  rw [reach_states (f := answersOn .resize .stream State.watching json.result step) (g := step) _
      (answersOn_state .resize .stream State.watching json.result step) _,
    reach_readOnlyStream] at held
  have refused :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
              (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
          sizable_one).2.1
      rfl
  have last := congrArg List.getLast? refused
  simp [answersOn, occasion?_sizing, State.watching, Watch.kind] at last

theorem SubscriptionsExact.rejects_mutesOn_resize_attaching :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .attaching impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .resize .attaching State.watching step) (g := step) _
      (mutesOn_state .resize .attaching State.watching step) _,
    reach_attach] at held
  have refused :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
              (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.1
          sizable_one).2.2
      rfl
  simp [mutesOn, occasion?_sizing, State.watching, Watch.kind] at refused

theorem SubscriptionsExact.rejects_mutesOn_resize_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .resize .tabling State.watching step) (g := step) _
      (mutesOn_state .resize .tabling State.watching step) _,
    reach_tabling] at held
  have refused :=
    ((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 0 1
          (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.1
      unsizable_zero
  simp [mutesOn, occasion?_sizing, State.watching, Watch.kind] at refused

theorem SubscriptionsExact.rejects_mutesOn_parting_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .parting .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++ [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn .parting .stream State.watching step) (g := step) _
      (mutesOn_state .parting .stream State.watching step) _,
    reach_sized] at held
  have settled :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
            (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.1
        (.stream false [] { awaiting := [{ asker := .integer 3, owed := 1 }] })
        { awaiting := [{ asker := .integer 3, owed := 1 }] } rfl rfl).1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Link.settle] at settled

theorem SubscriptionsExact.rejects_partedEnds :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.partedEnds impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.partedEnds, impl] at held
  rw [reach_avoiding (f := partedEnds step) (g := step) _ (Event.isOn .parting)
      (partedEnds_off step) _ (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_stream] at held
  have readOnly :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
            (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.1
        (.stream false [] {}) {} rfl rfl).2.1
  simp [partedEnds, step, unwatched, State.phase, State.watching, State.dropWatch] at readOnly

theorem SubscriptionsExact.rejects_keepsOn_parting_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .parting .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++ [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .parting .stream State.watching step) (g := step) _
      (Event.isOn .parting) (keepsOn_off .parting .stream State.watching step) _
      (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_sized] at held
  have drained :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
            (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.1
        (.stream false [] { awaiting := [{ asker := .integer 3, owed := 1 }] })
        { awaiting := [{ asker := .integer 3, owed := 1 }] } rfl rfl).2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Watch.link?, Link.drained] at drained

theorem SubscriptionsExact.rejects_keepsOn_reply_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .reply .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++ [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn .reply .stream State.watching step) (g := step) _
      (Event.isOn .reply) (keepsOn_off .reply .stream State.watching step) _
      (avoids_lines (o := .reply) rfl rfl _ rfl),
    reach_sized] at held
  have heard :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
            (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (.stream false [] { awaiting := [{ asker := .integer 3, owed := 1 }] })
        { awaiting := [{ asker := .integer 3, owed := 1 }] } rfl rfl).2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Watch.withLink, Link.hear,
    Awaiting.hear] at heard

theorem SubscriptionsExact.rejects_answersOn_reply_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersOn .reply .stream impl json.result) json C Sc R colCount utf8s trim
        P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.answersOn, impl] at held
  rw [reach_states (f := answersOn .reply .stream State.watching json.result step) (g := step) _
      (answersOn_state .reply .stream State.watching json.result step) _,
    reach_stream] at held
  have quiet :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
            (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (.stream false [] {}) {} rfl rfl).1
  simp [answersOn, Event.occasion?, State.watching, Watch.kind, Link.hear, Awaiting.hear] at quiet

theorem SubscriptionsExact.rejects_hostless_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.hostless .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held := h.2.2.1 cleanHandshake
  simp only [Machine.hostless, impl] at held
  rw [hostless_handshake .table, reach_cleanHandshake] at held
  have opened :
    (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) tableLine).1 =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .tabling false none)] } :
        StateRec) := by
    have tabled := reach_tabling
    rw [reach_append, reach_cleanHandshake] at tabled
    exact tabled
  have hosted :=
    ((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 2) (.integer 3) "" [] 1 1
          (.ok .null) ⟨"a@h", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.tabling false none) rfl
      (by
        rw [hostless_tabling, opened]
        rfl)
  simp [Watch.host?, named] at hosted

theorem SubscriptionsExact.rejects_hostless_attach :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.hostless .attach impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held := h.2.2.1 cleanHandshake
  simp only [Machine.hostless, impl] at held
  rw [hostless_handshake .attach, reach_cleanHandshake] at held
  have opened :
    (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) attachLine).1 =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching false none)] } :
        StateRec) := by
    have attached := reach_attach
    rw [reach_append, reach_cleanHandshake] at attached
    exact attached
  have hosted :=
    ((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 2) (.integer 3) "" [] 1 1
          (.ok .null) ⟨"", none⟩ ⟨none, "a@h", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (.attaching false none) rfl
      (by
        rw [hostless_attaching, opened]
        rfl)
  simp [Watch.host?, named] at hosted

theorem SubscriptionsExact.rejects_detachKept :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.detachKept impl json.reader) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.detachKept, impl, json_reader] at held
  rw [detachKept_attach, reach_attach] at held
  have ended :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
            (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.1
        (.attaching false none) rfl (.inl ⟨false, none, rfl⟩)).2
  rw [detachKept_held State.watching step] at ended
  · simp [State.watching] at ended
  · rfl

theorem SubscriptionsExact.rejects_unnoted :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unnoted impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) []])
  simp only [Machine.unnoted, impl] at held
  rw [reach_states (f := unnoted step) (g := step) _ (fun _ ev => by cases ev <;> rfl) _,
    reach_stream] at held
  exact
    controls_reach_rejects_unnoted _ (.integer 2) (.stream false [] {}) {}
      (by simp [State.watching]) rfl rfl (held protocolVersion rfl).2.2.2.2.1

theorem SubscriptionsExact.rejects_unsubscribedUnanswered :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unsubscribedUnanswered impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.unsubscribedUnanswered, impl] at held
  rw [reach_states (f := unsubscribedUnanswered step) (g := step) _
      (fun _ ev => by cases ev <;> rfl) _,
    reach_attach] at held
  exact
    controls_reach_rejects_unsubscribedUnanswered _ protocolVersion rfl (.integer 2)
      (.attaching false none) (by simp [State.watching]) (.inr (.inl ⟨false, none, rfl⟩))
      (held protocolVersion rfl).2.2.2.2.1

theorem SubscriptionsExact.rejects_unsubscribedUnsettled :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unsubscribedUnsettled impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid },
          sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.unsubscribedUnsettled, impl] at held
  rw [reach_states (f := unsubscribedUnsettled step) (g := step) _ (fun _ ev => by cases ev <;> rfl)
      _,
    reach_sizedTable] at held
  exact
    controls_reach_rejects_unsubscribedUnsettled _ protocolVersion rfl (.integer 2)
      (.table false 0 none blankGrid {} { awaiting := [{ asker := .integer 3, owed := 1 }] })
      (by simp [State.watching]) rfl (held protocolVersion rfl).2.2.2.2.1

theorem SubscriptionsExact.rejects_unsubscribeKept :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unsubscribeKept impl json.reader) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.unsubscribeKept, impl, json_reader] at held
  rw [unsubscribeKept_attach, reach_attach] at held
  have ended :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
            (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.1
        (.attaching false none) rfl (.inr (.inl ⟨false, none, rfl⟩))).2
  rw [unsubscribeKept_held State.watching step] at ended
  · simp [State.watching] at ended
  · rfl

theorem SubscriptionsExact.rejects_keysTyped :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keysTyped impl json.reader) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 cleanHandshake
  simp only [Machine.keysTyped, impl, json_reader] at held
  rw [keysTyped_handshake, reach_cleanHandshake] at held
  have unread :=
    (((held protocolVersion rfl).2.2.2.2.2.1 (.integer 2) (.integer 3) [halfPixel]).2
        halfPixel_unread).1
  have unsubscribed :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (.integer 3) "" [] 1 1
              (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).1
          (by simp [Base64.decode])).2.2
      rfl
  rw [keysTyped_unread _ _ _ _ _ halfPixel_unread] at unread
  rw [keysTyped_typing, unread] at unsubscribed
  simp [ExactJSON.RPC.response, ExactJSON.RPC.Error.value, noSuchSubscription,
    ExactJSON.RPC.invalidParams, unreadStroke, tableOf_eq_tableOf_iff, List.lookup] at unsubscribed

end

end Linger.App.Serve
