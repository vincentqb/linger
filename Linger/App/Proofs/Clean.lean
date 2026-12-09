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
import all Linger.Display.Proofs.Listing
import all Linger.Session.Proofs.Session
-- The proof layer is module-private, so `utf8_eq_utf8EncodeChar` arrives through `import all`.
import all Terminal.Proofs.Render

/-! # Clean text: what linger writes to a terminal

`writes_clean` states once, as `Linger.App.WritesClean`, that everything linger writes to a
terminal is clean text. The headlines it took the place of are derived here of any parts that meet
it, and it is proved of linger's own. -/

public section

namespace Linger.App

variable {V S W F : Type}
  {rowText : Option Nat → Display.Listing.Layout → List (String × String) → List Char}
  {terminalListing : Bool → Option Nat → List (List (String × String)) → List UInt8}
  {records : List (List (String × String)) → List Serve.Record}
  {notification : String → String → List UInt8}
  {boot : V → List (String × String) → List (String × String) → S}
  {load : List UInt8 → Option (S × W)} {step : S → Session.Event → S × List F}
  {infoText : S → List UInt8}
  {pick : Selector.Picker.State → Selector.Key → Selector.Picker.Outcome}
  {enter :
    Selector.Picker.State →
      List String → Option String → List String → List (String × String) → Selector.Picker.State}
  {relist :
    Selector.Picker.State → Bool → List String → List (String × String) → Selector.Picker.State}
  {frame :
    Selector.Picker.State →
      Selector.Picker.Snapshot →
      (String → Display.Status.Status) → Bool → Bool → Bool → Option Nat → Nat → Nat → List UInt8}
  {frameRows :
    Selector.Picker.State →
      Selector.Picker.Snapshot →
      (String → Display.Status.Status) →
      Bool → Bool → Bool → Option Nat → Nat → Nat → List (List UInt8)}
  {update : List (List UInt8) → List (List UInt8) → List UInt8} {enterAnsi exitAnsi : List UInt8}
  {titleAnsi : String → List UInt8} {titleUpdate : V → String → List UInt8}
  {screenText history : V → List UInt8} {leaveAnsi : List UInt8}

/-- **`rowText_clean`, which `writes_clean` replaced**: of any parts that write clean text, a
listing row's text is printable. -/
theorem WritesClean.rowText_clean
    (h :
      WritesClean rowText terminalListing records notification boot load step infoText pick enter
        relist frame frameRows update enterAnsi exitAnsi titleAnsi titleUpdate screenText history
        leaveAnsi)
    (width : Option Nat) (layout : Display.Listing.Layout) (info : List (String × String)) :
    ∀ c ∈ rowText width layout info, Display.Printable c := h.1 width layout info

/-- **`records_clean`, which `writes_clean` replaced**: of any parts that write clean text, each
key and field of the records `serve` and `ls --porcelain` give is printable, so of the characters
ExactJSON escapes (`ExactJSON.mustEscape`) it holds only the line and paragraph separators. -/
theorem WritesClean.records_clean
    (h :
      WritesClean rowText terminalListing records notification boot load step infoText pick enter
        relist frame frameRows update enterAnsi exitAnsi titleAnsi titleUpdate screenText history
        leaveAnsi)
    (rows : List (List (String × String))) (record : Serve.Record) (key : String)
    (field : Display.Listing.Field) (listed : record ∈ records rows)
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
      WritesClean rowText terminalListing records notification boot load step infoText pick enter
        relist frame frameRows update enterAnsi exitAnsi titleAnsi titleUpdate screenText history
        leaveAnsi)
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
    (∀ withColor width rows, Display.Clean (Display.Listing.terminalListing withColor width rows)) ∧
      (∀ state snapshot statusOf loaded withColor savedTmux remoteAge cols rows,
        Display.Clean
          (Selector.Picker.frame state snapshot statusOf loaded withColor savedTmux remoteAge cols
            rows)) ∧
      (∀ state snapshot statusOf loaded withColor savedTmux remoteAge cols rows,
        ∀
          row ∈
            Selector.Picker.frameRows state snapshot statusOf loaded withColor savedTmux remoteAge
              cols rows,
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
      Display.Clean Terminal.Render.leaveAnsi := by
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

/-- **linger writes clean text**: its parts meet `WritesClean`, each at every state, the chooser's
and the daemon's among them. -/
theorem writes_clean_holds :
    WritesClean Display.Listing.rowText Display.Listing.terminalListing Serve.records
      Display.Alert.notification Session.State.boot Session.Handoff.load Session.step
      Session.infoText Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
      Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
      Selector.Picker.enterAnsi Selector.Picker.exitAnsi Terminal.Title.ansi Terminal.Title.update
      Terminal.Render.screenText Terminal.Render.history Terminal.Render.leaveAnsi := by
  obtain
    ⟨listing, frames, rows, update, enterAnsi, exitAnsi, titles, titleUpdates, screens, histories,
      -, notifications, leave⟩ :=
    writes_clean
  exact
    ⟨Display.Listing.rowText_printable, listing, fun rows record key field listed held c member =>
      (Display.Listing.records_clean rows record key field listed held c member).1, notifications,
      fun _ _ s _ => infoText_plain s,
      fun _ _ s _ snapshot statusOf loaded withColor savedTmux remoteAge cols rowCount =>
      ⟨frames s snapshot statusOf loaded withColor savedTmux remoteAge cols rowCount,
        rows s snapshot statusOf loaded withColor savedTmux remoteAge cols rowCount⟩,
      update, enterAnsi, exitAnsi, titles, titleUpdates, screens, histories, leave⟩

end Linger.App
