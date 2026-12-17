module

public import Linger.App.CoreSpec
public import ExactJSON.Canonical
import all Linger.App.CoreCode.Serve
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Listing
import Linger.Selector.CoreCode.Picker
import Linger.Session.CoreCode
import Linger.Session.CoreCode.Handoff
import Terminal.CoreCode.Render
import Terminal.CoreCode.Title
import Linger.Display.Proofs.Clean
import Linger.Display.Proofs.Record
import Linger.Selector.Proofs.Frame
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Title
import all Linger.Display.Proofs.Listing
import all Linger.Session.Proofs.Session
-- The proof layer is module-private, so `utf8_eq_utf8EncodeChar` arrives through `import all`.
import all Terminal.Proofs.Render
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json

/-! # Clean text: what linger writes to a terminal

`writes_clean` states once, as `Linger.App.WritesClean`, that everything linger writes to a
terminal is clean text. The headlines it took the place of are derived here of any parts that meet
it, and it is proved of linger's own. -/

public section

namespace Linger.App

variable {V S W F : Type} {L : Display.Listings} {J : Serve.Json}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Session.Event → S × List F}
  {infoText : S → List UInt8} {Sel : Selector.Machine} {titleAnsi : String → List UInt8}
  {titleUpdate : V → String → List UInt8} {screenText history : V → List UInt8}
  {leaveFrom : Bool → Nat → List UInt8}

/-- **`rowText_clean`, which `writes_clean` replaced**: of any parts that write clean text, a
listing row's text is printable. -/
theorem WritesClean.rowText_clean
    (h :
      WritesClean L J boot load step infoText Sel titleAnsi titleUpdate screenText history
        leaveFrom)
    (width : Option Nat) (layout : Display.Listing.Layout) (info : List (String × String)) :
    ∀ c ∈ L.rowText width layout info, Display.Printable c := fun c member =>
  (h.1 width layout info c member).1

/-- **`records_clean`, which `writes_clean` replaced**: of any parts that write clean text, each
key and field of the records `serve` and `ls --porcelain` give is printable, so of the characters
ExactJSON escapes (`ExactJSON.mustEscape`) it holds only the line and paragraph separators. -/
theorem WritesClean.records_clean
    (h :
      WritesClean L J boot load step infoText Sel titleAnsi titleUpdate screenText history
        leaveFrom)
    (rows : List (List (String × String))) (record : Serve.Record) (key : String)
    (field : Display.Listing.Field) (listed : record ∈ J.records rows)
    (held : record[key]? = some field) :
    ∀ c ∈ key.toList ++ field.render.toList,
      Display.Printable c ∧ (ExactJSON.mustEscape c = true → c = '\u2028' ∨ c = '\u2029') :=
  fun c member =>
    have printable := h.2.2.1 rows record key field listed held c member
    ⟨printable, Display.Listing.mustEscape_printable printable⟩

/-- **`infoText_text`, which `writes_clean` replaced**: of any parts that write clean text, at
every state a daemon runs, its `info` reply is the UTF-8 of tabs, newlines and printable
characters. -/
theorem WritesClean.infoText_text
    (h :
      WritesClean L J boot load step infoText Sel titleAnsi titleUpdate screenText history
        leaveFrom)
    {o : Session.Origin V} {pre : List Session.Event} {s : S}
    (reached : Session.reach boot load step o pre = some s) :
    ∃ cs : List Char,
      infoText s = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\t' ∨
            c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) :=
  h.2.2.2.2.1 o pre s reached

end Linger.App

end

namespace Linger.App

/-- The `info` reply is the UTF-8 of tabs, newlines and printable characters at every state, the
headline `infoText_text` stated before `writes_clean` took its place, over every state rather than
every state a daemon runs. -/
theorem infoText_plain (s : Session.State) :
    ∃ cs : List Char,
      Session.infoText s = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\t' ∨
            c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  obtain ⟨cs, text, safe⟩ := Session.infoText_text s
  refine ⟨cs, ?_, safe⟩
  rw [text]
  exact congrArg (cs.flatMap ·) (funext Terminal.Render.utf8_eq_utf8EncodeChar)

/-- What linger writes to a terminal is clean, the headline `writes_clean` stated before it took
the place of `rowText_clean`, `records_clean` and `infoText_text`: over every state of the chooser
and of the session, where it now speaks of every state a chooser holds and a daemon runs. -/
theorem writes_clean :
    (∀ paint width rows, Display.Clean (Display.Listing.terminalListing paint width rows)) ∧
      (∀ state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
        Display.Clean
          (Selector.Picker.frame state snapshot statusOf loaded paint savedTmux remoteAge cols
            rows)) ∧
      (∀ state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
        ∀
          row ∈
            Selector.Picker.frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols
              rows,
          Display.Clean row) ∧
      (∀ before after : List (List UInt8),
        (∀ row ∈ after, Display.Clean row) → Display.Clean (Selector.Picker.update before after)) ∧
      Display.Clean Selector.Picker.enterAnsi ∧
      Display.Clean Selector.Picker.exitAnsi ∧
      (∀ title, Display.Clean (Terminal.Title.ansi title)) ∧
      (∀ v title, Display.Clean (Terminal.Title.update v title)) ∧
      (∀ v, Display.Clean (Terminal.Render.screenText v)) ∧
      (∀ v, Display.Clean (Terminal.Render.history v)) ∧
      (∀ s, Display.Clean (Session.infoText s)) ∧
      (∀ name notice, Display.Clean (Display.Alert.notification name notice)) ∧
      ∀ width, Display.Clean (Terminal.Render.leaveAnsi width) := by
  have info (s : Session.State) : Display.Clean (Session.infoText s) := by
    obtain ⟨cs, text, safe⟩ := infoText_plain s
    rw [text]
    exact
      Display.clean_text fun c hc =>
        (safe c hc).elim (fun tab => .inr (.inr tab)) fun rest =>
          rest.elim (fun newline => .inr (.inl newline)) .inl
  exact
    ⟨Display.terminalListing_clean, Selector.Picker.frame_clean, Selector.Picker.frameRows_clean,
      Selector.Picker.update_clean, Selector.Picker.enterAnsi_clean, Selector.Picker.exitAnsi_clean,
      Display.title_ansi_clean, Display.title_update_clean, Display.screenText_clean,
      Display.history_clean, info, Display.Alert.notification_clean, Display.leaveAnsi_clean⟩

/-- **linger writes clean text, and draws what it draws as written**: its parts meet `WritesClean`,
each at every state, the chooser's and the daemon's among them. -/
theorem writes_clean_holds :
    WritesClean Display.listing Serve.json Session.State.boot Session.Handoff.load Session.step
      Session.infoText Selector.impl Terminal.Title.ansi Terminal.Title.update
      Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveFrom := by
  obtain ⟨-, -, -, -, enterAnsi, exitAnsi, titles, titleUpdates, screens, histories, -, -, -⟩ :=
    writes_clean
  exact
    ⟨Display.Listing.rowText_drawable, Display.terminalListing_drawn,
      fun rows record key field listed held c member =>
      (Display.Listing.records_clean rows record key field listed held c member).1,
      Display.Alert.notification_drawn, fun _ _ s _ => infoText_plain s,
      fun _ _ s _ snapshot statusOf loaded paint savedTmux remoteAge cols rowCount =>
      ⟨Selector.Picker.frame_drawn s snapshot statusOf loaded paint savedTmux remoteAge cols
          rowCount,
        Selector.Picker.frameRows_drawn s snapshot statusOf loaded paint savedTmux remoteAge cols
          rowCount⟩,
      Selector.Picker.update_drawn, enterAnsi, exitAnsi, titles, titleUpdates,
      fun v session application summary capacity free =>
      Display.title_update_drawn v _
        (Display.Title.compose_bidi session application summary capacity free),
      screens, histories, Display.leaveFrom_clean⟩

end Linger.App
