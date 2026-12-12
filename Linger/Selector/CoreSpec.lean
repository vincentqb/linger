module

public import Linger.Display.CoreSpec
public import Linger.Target.CoreSpec

public section

/-! # What selector headlines are stated in

The actions the selector takes, the state of one selection visit, the listing it shows, what one
action leads to and what keys pressed in order lead to, the events its listings follow: which of
them query remote hosts, the states a visit reaches, and what the chooser does at each of them. The
wrong parts the kills put in place of linger's are in `Linger.Selector.CoreSpec.Wrong`. -/

namespace Linger.Selector

/-- One selector action, independent of the key that requests it. -/
inductive Key where
  /-- Append a character to the query. -/
  | text (char : Char)
  /-- Delete the query's last character. -/
  | backspace
  /-- Empty the query. -/
  | clear
  /-- Move the cursor up one row, and from the first row to the last. -/
  | up
  /-- Move the cursor down one row, and from the last row to the first. -/
  | down
  /-- Move the cursor to the first row. -/
  | first
  /-- Move the cursor to the last row. -/
  | last
  /-- Act on the selected row. -/
  | accept
  /-- Leave without a choice. -/
  | cancel
  /-- Delete the character under the cursor, or end the input when the query is empty, as Ctrl-D
  does in a line editor and in fzf (`delete-char/eof`). The cursor sits after the query, where
  there is no character, so a query stays as it is. -/
  | deleteCharEof
  /-- Clear and redraw the screen, and list the sessions again, the remote hosts' included. -/
  | refresh
  deriving BEq, Repr

end Linger.Selector

namespace Linger.Selector.Picker

/-- One selection visit over the displayed snapshot's targets. -/
structure State where
  /-- Targets of the displayed snapshot. -/
  candidates : List String
  /-- The typed text that filters rows and, when nonempty, names the creation target. -/
  query : String := ""
  /-- Index of the selected row in `items`; zero when there are none. -/
  cursor : Nat := 0
  /-- Whether `items` may offer a creation row; false for read-only visits and saved
  catalogs. -/
  allowCreate : Bool := true
  /-- Each target's description, which the query matches as it matches the target. -/
  descriptions : List (String × String) := []
  deriving BEq, Repr

/-- Exact targets plus the complete metadata records that produced them. Equality
includes metadata, so a status-only change still invalidates the displayed frame. -/
structure Snapshot where
  /-- The listing's exact targets, in order and without duplicates. -/
  candidates : List String := []
  /-- The listing's records, a line each, from which the picker reads each target's metadata. -/
  records : List (List (String × String)) := []
  /-- The columns the picker lays rows out in, fixed while a visit keeps its view; none lays them
  out for these rows. -/
  layout : Option Linger.Display.Listing.Layout := none
  deriving BEq, Repr, Inhabited

/-- The result of one action: a next state, or a decision for the executor. -/
inductive Outcome where
  /-- Keep selecting from this state. -/
  | stay (state : State)
  /-- Attach to this listed target. -/
  | attach (target : String)
  /-- Create a session with exactly this target. -/
  | create (target : String)
  /-- Leave without a choice. -/
  | cancel
  deriving BEq, Repr

/-- The outcome of pressing `keys` in order from `s`, each as `step` decides it in the state the
key before it left: a key that ends the visit ends it, and the keys after it are not pressed. -/
@[expose]
def press (step : State → Key → Outcome) (s : State) : List Key → Outcome
  | [] => .stay s
  | key :: keys =>
    match step s key with
    | .stay next => press step next keys
    | outcome => outcome

/-- What a chooser's listings follow: a key it reads, or a listing it starts, each second or at
once when remote rows are due. -/
inductive Event where
  /-- The chooser read a key that requests this action. -/
  | key (key : Key)
  /-- The chooser starts a listing. -/
  | list
  deriving BEq, Repr

/-- Whether an event is a key the chooser read, rather than a listing it starts. -/
@[expose]
def Event.isKey : Event → Bool
  | .key _ => true
  | .list => false

/-- Whether a listing the chooser starts after `events`, since it opened, queries remote hosts,
as `next` decides after each event from whether they were due before it: they are when the
chooser opens. -/
@[expose]
def due (next : Bool → Event → Bool) (events : List Event) : Bool := events.foldl next true

/-- What a chooser visit does to its state: a key it reads, the listing it enters with, or a later
listing, which lists its rows again. -/
inductive Op where
  /-- The chooser read a key that requests this action. -/
  | key (key : Key)
  /-- The visit's first listing gave the targets `ordered`, as a view sorts them, and their
  descriptions, to a visit that returns from a view that showed `shown`, to `focus`. -/
  |
  enter (shown : List String) (focus : Option String) (ordered : List String)
    (descriptions : List (String × String))
  /-- A later listing gave the targets `ordered`, as a view sorts them, and their descriptions,
  sorted again when `resort` asks for it, as on the refresh key. -/
  | relist (resort : Bool) (ordered : List String) (descriptions : List (String × String))

/-- The state a visit opens in, before its first listing: no rows, an empty query and the cursor on
the first row, offering creation when the visit allows it. -/
@[expose]
def opening (allowCreate : Bool) : State := { candidates := [], allowCreate }

/-- The outcome of a visit's operations `ops`, in order, from `s`: each key as `step` decides it in
the state the operation before it left, a key that ends the visit ending it, and each listing as
`enter` or `relist` takes it. -/
@[expose]
def visit (step : State → Key → Outcome)
    (enter : State → List String → Option String → List String → List (String × String) → State)
    (relist : State → Bool → List String → List (String × String) → State) (s : State) :
    List Op → Outcome
  | [] => .stay s
  | .key key :: ops =>
    match step s key with
    | .stay next => visit step enter relist next ops
    | outcome => outcome
  | .enter shown focus ordered descriptions :: ops =>
    visit step enter relist (enter s shown focus ordered descriptions) ops
  | .relist resort ordered descriptions :: ops =>
    visit step enter relist (relist s resort ordered descriptions) ops

/-- **The states a chooser holds**: `p` holds of every state a visit reaches from the state it
opens in, whatever keys it reads and listings it takes, given how it steps on a key, enters with
its first listing and lists its rows again. A visit opens in `opening`, then takes each key and
listing in turn until a key ends it, so every state it holds is one of these. -/
@[expose]
def Reached (step : State → Key → Outcome)
    (enter : State → List String → Option String → List String → List (String × String) → State)
    (relist : State → Bool → List String → List (String × String) → State) (p : State → Prop) :
    Prop := ∀ allowCreate ops s, visit step enter relist (opening allowCreate) ops = .stay s → p s

/-! ## The rows a state shows, what each key does, and what gives the terminal back -/

/-- Typing stops extending the query at this many Unicode scalars. -/
@[expose]
def maxQueryLength : Nat := 256

/-- A selectable row: a listed target or the explicit creation choice. -/
inductive Item where
  /-- A target from the listing. -/
  | existing (target : String)
  /-- Creation of a session with exactly this target. -/
  | create (target : String)
  deriving BEq, Repr

/-- The exact target a row attaches to or creates. -/
@[expose]
def Item.target : Item → String
  | .existing target | .create target => target

/-- **Whether a query finds a text**: the query's characters appear in the text in order, each
ASCII capital of either folded to lower case (`Char.toLower`), with neither Unicode case folding
nor normalization. -/
@[expose]
def finds (query text : String) : Bool :=
  (query.toList.map Char.toLower).isSublist (text.toList.map Char.toLower)

/-- The target a state's creation row creates: its query, or `Target.Name.defaultName` when the
query is empty. -/
@[expose]
def created (s : State) : String :=
  if s.query.isEmpty then Linger.Target.Name.defaultName else s.query

/-- **The rows a state shows**, in order: each listed target its query finds, by name or by
description (`finds`), as the listing orders them, then, when the state offers creation, the row
that creates its target (`created`), when that is a target, a word of the one target grammar over
the names a command takes (`Target.Remote.validOf`, `Target.Name.accepting`), that the listing
does not hold. -/
@[expose]
def rows (s : State) : List Item :=
  (s.candidates.filter fun target =>
          finds s.query target || finds s.query ((s.descriptions.lookup target).getD "")).map
      Item.existing ++
    if
        s.allowCreate && Linger.Target.Remote.validOf Linger.Target.Name.accepting (created s) &&
          !s.candidates.contains (created s) then
      [.create (created s)]
    else []

/-- **What a key does** at a state, as fzf's and readline's keys do: a character a terminal
prints (`Display.Printable`) extends the query while it holds fewer than `maxQueryLength`
characters, and any other character leaves the state as it is; backspace deletes the query's last
character and clear empties it; each edit puts the cursor on the first row; up and down move the
cursor around the rows (`rows`) as a cycle, and first and last to the first row and the last;
Enter attaches to the listed target under the cursor, creates the target of the creation row under
it, and with no row under it leaves the state as it is; the cancel key leaves; Ctrl-D leaves on an
empty query and otherwise leaves the state as it is; and refresh leaves it as it is, what it
fetches and repaints being the executor's. -/
@[expose]
def onKey (s : State) : Key → Outcome
  | .text c =>
    if Linger.Display.Printable c ∧ s.query.length < maxQueryLength then
      .stay
        { s with
          query := s.query.push c, cursor := 0 }
    else .stay s
  | .backspace =>
    .stay
      { s with
        query := String.ofList s.query.toList.dropLast, cursor := 0 }
  | .clear =>
    .stay
      { s with
        query := "", cursor := 0 }
  | .up =>
    .stay
      (if (rows s).length = 0 then s
      else { s with cursor := (s.cursor + (rows s).length - 1) % (rows s).length })
  | .down =>
    .stay (if (rows s).length = 0 then s else { s with cursor := (s.cursor + 1) % (rows s).length })
  | .first => .stay { s with cursor := 0 }
  | .last => .stay { s with cursor := (rows s).length - 1 }
  | .accept =>
    match (rows s)[s.cursor]? with
    | some (.existing target) => .attach target
    | some (.create target) => .create target
    | none => .stay s
  | .cancel => .cancel
  | .deleteCharEof => if s.query = "" then .cancel else .stay s
  | .refresh => .stay s

/-- **What a chooser writes as it gives the terminal back**, in the standard sequences that say
it: every attribute off (SGR 0), bracketed paste off (DECRST 2004), the cursor shown (DECSET 25)
and the main screen, the cursor where it was before the chooser took the terminal (DECRST
1049). -/
@[expose]
def handback : List Terminal.Vt.Ref.Seq :=
  [.sgr [.reset], .set .paste false, .set .cursor true, .set .alt false]

end Linger.Selector.Picker

namespace Linger.Selector

/-- **What a chooser is made of**: how it steps on a key, enters with its first listing and lists
its rows again, counts the rows its query matches, paints a frame and each of its rows and updates
the rows one frame paints to another's, decides when a listing queries remote hosts, takes the
terminal and gives it back, reads a listing and the fields of a listed target's row, and keeps the
rows a listing found no answer for. -/
structure Machine where
  /-- What one action does to a visit's state: a next state, or a decision for the executor. -/
  step : Picker.State → Key → Picker.Outcome
  /-- The state a visit's first listing leaves, of the targets a view showed, the one to return
  to, if any, the listed targets as a view sorts them and their descriptions. -/
  enter :
    Picker.State → List String → Option String → List String → List (String × String) → Picker.State
  /-- The state a later listing leaves, of whether it sorts again, the listed targets as a view
  sorts them and their descriptions. -/
  relist : Picker.State → Bool → List String → List (String × String) → Picker.State
  /-- How many listed rows a state's query matches. -/
  matchCount : Picker.State → Nat
  /-- A frame's bytes, of a state, the snapshot shown, each target's status, whether a listing has
  loaded, whether the frame colors, whether it shows a saved tmux session, the age of the remote
  rows, if any, and the terminal's columns and rows. -/
  frame :
    Picker.State →
      Picker.Snapshot →
      (String → Display.Status.Status) → Bool → Bool → Bool → Option Nat → Nat → Nat → List UInt8
  /-- Each row of a frame as its own paint, of the same. -/
  frameRows :
    Picker.State →
      Picker.Snapshot →
      (String → Display.Status.Status) →
      Bool → Bool → Bool → Option Nat → Nat → Nat → List (List UInt8)
  /-- What turns a terminal that shows the rows one frame paints into one that shows another's. -/
  update : List (List UInt8) → List (List UInt8) → List UInt8
  /-- Whether remote rows are due after an event, of whether they were due before it. -/
  fetch : Bool → Picker.Event → Bool
  /-- What a chooser writes when it takes the terminal. -/
  enterAnsi : List UInt8
  /-- What a chooser writes when it gives the terminal back. -/
  exitAnsi : List UInt8
  /-- The snapshot a listing's text gives, or why it gives none. -/
  parseSnapshot : String → Except String Picker.Snapshot
  /-- The fields of a listed target's row in a snapshot. -/
  row : Picker.Snapshot → String → List (String × String)
  /-- The snapshot a later listing shows, of the snapshot the listing before it showed, the one it
  read and each target's status as the one it read says: a live target it found no answer for,
  which the snapshot before it listed, shows that snapshot's row. -/
  hold : Picker.Snapshot → Picker.Snapshot → (String → Display.Status.Status) → Picker.Snapshot

end Linger.Selector

namespace Linger.Selector.Picker

/-- **The chooser does only what one asks of it**, given its parts (`Selector.Machine`), how it
steps on a key, enters with its first listing, lists its rows again and counts the rows its query
matches, and listings (`Linger.Display.Listings`), whose `hidden` counts the rows it leaves out: at
every state a visit reaches (`Reached`), it attaches only to a listed target; it creates only on
Enter with the cursor on its create row, the row past those its query matches, and only a target
that is not listed, not empty, and a name a command takes (`Target.Name.Accepted`) before any `@`;
Ctrl-D ends the visit on an empty query and otherwise leaves the state as it is; every other key but
Enter and the cancel key keeps the visit going, as fzf's keys do; up and down move around the rows
as a cycle; typing a character never makes the query match more rows; and each key does what fzf's
and readline's keys do (`onKey`), over the rows the state shows (`rows`); the count of the rows
left out is the sum of the counts it names, when it names any; and the chooser gives the terminal
back with the standard sequences that turn every attribute and bracketed paste off, show the cursor
and return to the main screen (`handback`). -/
@[expose, reducible]
def Explicit (Sel : Machine) (L : Linger.Display.Listings) : Prop :=
  Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        (∀ key target, Sel.step s key = .attach target → target ∈ s.candidates) ∧
          (∀ key target,
            Sel.step s key = .create target →
              key = .accept ∧
                s.cursor = Sel.matchCount s ∧
                target ∉ s.candidates ∧
                target ≠ "" ∧ Linger.Target.Name.Accepted ((target.splitOn "@").headD "")) ∧
          Sel.step s .deleteCharEof = (if s.query = "" then .cancel else .stay s) ∧
          (∀ key,
            (∃ next, Sel.step s key = .stay next) ∨
              key = .accept ∨ key = .cancel ∨ key = .deleteCharEof) ∧
          (∀ n k,
            (∀ i, (∃ next, Sel.step { s with cursor := i } .accept = .stay next) ↔ n ≤ i) →
              s.cursor < n ∨ n = 0 →
              press Sel.step s (List.replicate k .down) =
                  .stay (if n = 0 then s else { s with cursor := (s.cursor + k) % n }) ∧
                press Sel.step s (List.replicate k .up) =
                  .stay
                    (if n = 0 then s else { s with cursor := ((s.cursor - k : Int) % n).toNat })) ∧
          (∀ c, Sel.matchCount { s with query := s.query.push c } ≤ Sel.matchCount s) ∧
          ∀ key, Sel.step s key = onKey s key) ∧
    (∀ targets,
      (L.hidden targets).2 = [] ∨ ((L.hidden targets).2.map (·.2)).sum = (L.hidden targets).1) ∧
    Sel.exitAnsi = handback.flatMap Terminal.Vt.Ref.Seq.bytes

end Linger.Selector.Picker
