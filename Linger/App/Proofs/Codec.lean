module

public import Linger.App.CoreCode.Codec
import ExactJSON.Lawful
import ExactJSON.Solution.Lookup
public import ExactJSON.Solution.Render
import Linger.Display.Proofs.Record

@[expose] public section

/-! # The codecs of `serve`'s typed values are lawful and write what the spec states

Each typed value's codec reads back what it writes, and reads a value as what writing writes of
the part of it the type sees (`ExactJSON.LawfulValue`), which ExactJSON derives (`derive_json`);
and it writes the object `Linger.App.CoreSpec` states of its type, so a value is read exactly
(`exactly`) when it is the object some typed value writes. -/

namespace Linger.App.Serve

open ExactJSON ExactJSON.Derive

/-! ## Lawfulness -/

/-- **An id's codec is lawful**: it reads a string, a number or null as the id it is, and nothing
else, so it sees all of what it reads. -/
instance : LawfulValue Id where
  fromValue_iff id w := by
    show (fromValue? w : Except String Id) = .ok id ↔ w = id.value
    cases w <;> cases id <;>
      simp [fromValue?, ExactJSON.RPC.RequestId.of?, ExactJSON.RPC.RequestId.value]
  view_toValue _ := rfl
  view_part w := Value.Part.refl w
  view_max _ _ h := h

/-- **A colour's codec is lawful**: it reads a natural integer as a palette index and a string as a
24-bit colour, and nothing else. -/
instance : LawfulValue Hue where
  fromValue_iff h w := by
    show fromValue? w = .ok h ↔ w = h.json
    cases w with
    | integer value =>
      cases h with
      | index n =>
        simp only [fromValue?, Hue.json]
        constructor
        · intro read
          split at read
          · cases read
            simp only [Value.integer.injEq]
            omega
          · cases read
        · intro same
          cases same
          simp
      | rgb text =>
        simp only [fromValue?, Hue.json]
        constructor
        · intro read
          split at read <;> cases read
        · intro same
          cases same
    | string text => cases h <;> simp [fromValue?, Hue.json]
    | _ => cases h <;> simp [fromValue?, Hue.json]
  view_toValue _ := rfl
  view_part w := Value.Part.refl w
  view_max _ _ h := h

derive_json LawfulValue for NoParams, Named, Listed, Attaching, Tabling, Starting, Sending,
  Renaming, Capturing, Resizing, Subscription, Keys, Stroke, Strokes, Sized, Info, Initialize,
  Style, Numbered, Scrolled, Cursor, Shows, Result, Changed, ScreenChanged, HistoryChanged, Output,
  Abilities, Server, Welcome, Table.Peer.Control

end Linger.App.Serve

namespace Linger.App.Serve

open ExactJSON ExactJSON.Derive

/-! ## What each codec writes -/

theorem present_opt (k : String) (s : List (String × Bool)) (o : Option Value)
    (es : List (Option Value)) :
    present ((k, true) :: s) (o :: es) = (o.map (k, ·)).toList ++ present s es := by cases o <;> rfl

theorem present_req (k : String) (s : List (String × Bool)) (v : Value) (es : List (Option Value)) :
    present ((k, false) :: s) (some v :: es) = (k, v) :: present s es := rfl

theorem toValue_strings (texts : List String) : toValue texts = strings texts := by
  simp [toValue, strings]

@[simp]
theorem toValue_bool (b : Bool) : toValue b = .boolean b := rfl

@[simp]
theorem toValue_string (text : String) : toValue text = .string text := rfl

@[simp]
theorem toValue_nat (n : Nat) : toValue n = .integer n := rfl

@[simp]
theorem toValue_hue (h : Hue) : toValue h = h.json := rfl

@[simp]
theorem toValue_id (id : Id) : toValue id = id.value := rfl

theorem tableOf_congr (l l' : List (String × Value)) (h : l = l') :
    Value.tableOf l = Value.tableOf l' := by
  subst h; rfl

theorem toValue_record (record : Record) : toValue record = record.json :=
  (codec_extTreeMap record).1

theorem toValue_records (records : List Record) :
    toValue records = .array (records.map Record.json).toArray := by
  rw [(codec_list records).1,
    show (toValue : Record → Value) = Record.json from funext toValue_record]

/-- Unfold a derived encoder to the object the spec states of its type, with the encoders of the
types it holds. -/
macro "codec_eq" " [" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
      (show record _ _ = _
       simp only [record, present_opt, present, optional, Option.map_map, Function.comp_def,
         toValue_bool, toValue_string, toValue_nat, toValue_hue, toValue_id, toValue_strings,
         toValue_record, toValue_records, NoParams.json, Named.json, Listed.json, Attaching.json,
         Tabling.json, Starting.json, Sending.json, Renaming.json, Capturing.json, Resizing.json,
         Subscription.json, Keys.json, Sized.json, Info.json, Initialize.json, Style.json, $more,*]
       try exact tableOf_congr _ _ (by simp)))

theorem toValue_listed (p : Listed) : toValue p = p.json := by codec_eq []

theorem toValue_attaching (p : Attaching) : toValue p = p.json := by codec_eq []

theorem toValue_tabling (p : Tabling) : toValue p = p.json := by codec_eq []

theorem toValue_style (p : Style) : toValue p = p.json := by codec_eq []

theorem toValue_noParams (p : NoParams) : toValue p = p.json := by codec_eq []

theorem toValue_named (p : Named) : toValue p = p.json := by codec_eq []

theorem toValue_starting (p : Starting) : toValue p = p.json := by codec_eq []

theorem toValue_sending (p : Sending) : toValue p = p.json := by codec_eq []

theorem toValue_renaming (p : Renaming) : toValue p = p.json := by codec_eq []

theorem toValue_capturing (p : Capturing) : toValue p = p.json := by codec_eq []

theorem toValue_resizing (p : Resizing) : toValue p = p.json := by codec_eq []

theorem toValue_subscription (p : Subscription) : toValue p = p.json := by codec_eq []

theorem toValue_keys (p : Keys) : toValue p = p.json := by codec_eq []

theorem toValue_stroke (s : Stroke) : toValue s = s.json := by
  cases s with
  | key alt? ctrl? name shift? => exact congrArg (ofTag "key") (by codec_eq [])
  | mouse action alt? button col ctrl? row shift? x? y? =>
    exact congrArg (ofTag "mouse") (by codec_eq [])
  | paste text => exact congrArg (ofTag "paste") (by codec_eq [])

theorem toValue_strokeList (events : List Stroke) :
    toValue events = .array (events.map Stroke.json).toArray := by
  rw [(codec_list events).1,
    show (toValue : Stroke → Value) = Stroke.json from funext toValue_stroke]

theorem toValue_strokes (p : Strokes) : toValue p = p.json := by
  codec_eq [Strokes.json, toValue_strokeList]

theorem toValue_sized (p : Sized) : toValue p = p.json := by codec_eq []

theorem toValue_info (p : Info) : toValue p = p.json := by codec_eq []

theorem toValue_initialize (p : Initialize) : toValue p = p.json := by
  codec_eq [toValue_noParams, toValue_info]

theorem toValue_span (s : Nat × Style) : toValue s = spanJson s := by
  obtain ⟨n, style⟩ := s
  rw [(codec_prod n style).1, toValue_nat, toValue_style]
  rfl

theorem toValue_spans (spans : List (Nat × Style)) :
    toValue spans = .array (spans.map spanJson).toArray := by
  rw [(codec_list spans).1,
    show (toValue : Nat × Style → Value) = spanJson from funext toValue_span]

theorem toValue_numbers (ns : List Nat) :
    toValue ns = .array (ns.map fun (n : Nat) => Value.integer n).toArray := by
  rw [(codec_list ns).1]
  rfl

theorem toValue_cursor (c : Cursor) : toValue c = c.json := by codec_eq [Cursor.json]

theorem toValue_numbered (r : Numbered) : toValue r = r.json := by
  codec_eq [Numbered.json, toValue_spans]

theorem toValue_numbereds (rows : List Numbered) :
    toValue rows = .array (rows.map Numbered.json).toArray := by
  rw [(codec_list rows).1,
    show (toValue : Numbered → Value) = Numbered.json from funext toValue_numbered]

theorem toValue_scrolled (r : Scrolled) : toValue r = r.json := by
  codec_eq [Scrolled.json, toValue_spans]

theorem toValue_scrolleds (lines : List Scrolled) :
    toValue lines = .array (lines.map Scrolled.json).toArray := by
  rw [(codec_list lines).1,
    show (toValue : Scrolled → Value) = Scrolled.json from funext toValue_scrolled]

theorem toValue_result (r : Result) : toValue r = r.json := by
  codec_eq [Result.json, Shows.members, toValue_cursor, toValue_numbereds]

theorem toValue_screenChanged (u : ScreenChanged) : toValue u = u.json := by
  codec_eq [ScreenChanged.json, toValue_result, toValue_cursor, toValue_numbereds, toValue_numbers]

theorem toValue_historyChanged (u : HistoryChanged) : toValue u = u.json := by
  codec_eq [HistoryChanged.json, toValue_result, toValue_scrolleds]

theorem toValue_output (u : Output) : toValue u = u.json := by
  codec_eq [Output.json, toValue_result]

theorem toValue_changed (u : Changed) : toValue u = u.json := by codec_eq [Changed.json]

theorem toValue_abilities (a : Abilities) : toValue a = a.json := by codec_eq [Abilities.json]

theorem toValue_server (p : Server) : toValue p = p.json := by codec_eq [Server.json]

theorem toValue_welcome (w : Welcome) : toValue w = w.json := by
  codec_eq [Welcome.json, toValue_abilities, toValue_server]

/-- A result's first member is its answer. -/
theorem Result.json_answer (r : Result) : member? "answer" r.json = some (.string r.answer) := by
  change r.json.get? "answer" = _
  rw [Result.json, get?_tableOf]
  simp

/-! ## The lines linger writes a host's `serve`

A request's and a notification's lines, rendered, are those linger wrote before the spec held
them, each JSON-RPC's object of its members by increasing key; and each typed value's params are
the object its codec writes (`toValue_attaching`, `toValue_sized` and the others above), so that
what linger writes a host's `serve` is what it wrote. -/

/-- linger's line of a request, rendered, is the request object, its members by increasing key. -/
theorem Remote.request_render (id : Nat) (method : String) (params : Value) :
    Remote.request Value.render id method params =
      (Value.render
            (.tableOf
              [("id", .integer id), ("jsonrpc", .string "2.0"), ("method", .string method),
                ("params", params)])).push
        '\n' := rfl

/-- linger's line of a notification, rendered, is the notification object, its members by
increasing key. -/
theorem Remote.notification_render (method : String) (params : Value) :
    Remote.notification Value.render method params =
      (Value.render
            (.tableOf
              [("jsonrpc", .string "2.0"), ("method", .string method), ("params", params)])).push
        '\n' := rfl

end Linger.App.Serve
