module

public import Linger.Display.CoreSpec
public import Linger.Target.CoreSpec

public section

/-! # What selector headlines are stated in

The actions the selector takes, the state of one selection visit, the listing it shows, what one
action leads to and what keys pressed in order lead to, the moves a wrong transition clamps, the
events its listings follow: which of them query remote hosts, the states a visit reaches, and what
the chooser does at each of them. -/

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

/-- A wrong transition: `step` with its moves clamped, as the chooser's were before they cycled:
up stops at the first row, and down moves only onto a row Enter acts on, so it stops at the last.
The headline that the moves cycle is shown to reject it. -/
@[expose]
def clamped (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .up => .stay { s with cursor := s.cursor - 1 }
  | .down =>
    match step { s with cursor := s.cursor + 1 } .accept with
    | .stay _ => .stay s
    | _ => .stay { s with cursor := s.cursor + 1 }
  | key => step s key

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

/-- A wrong part: a chooser that reads a list of its own, one session `mine`, whatever the listing
it runs prints. -/
@[expose]
def ownList (_ : String) : Except String Snapshot :=
  .ok { candidates := ["mine"], records := [[("name", "mine")]] }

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

/-- A wrong transition: `step`, but Ctrl-D ends the visit whatever the query holds. The headline
that Ctrl-D ends a visit only on an empty query is shown to reject it. -/
@[expose]
def eofCancels (step : State → Key → Outcome) (s : State) : Key → Outcome
  | .deleteCharEof => .cancel
  | key => step s key

/-- A wrong transition: `step`, but Enter creates what Enter on the row past those the query matches
would create, whichever row the cursor is on. The headline that the chooser creates only from its
create row is shown to reject it. -/
@[expose]
def createsAny (step : State → Key → Outcome) (matchCount : State → Nat) (s : State) : Key → Outcome
  | .accept =>
    match step { s with cursor := matchCount s } .accept with
    | .create target => .create target
    | _ => step s .accept
  | key => step s key

/-- **The chooser does only what one asks of it**, given how it steps on a key, enters with its
first listing, lists its rows again and counts the rows its query matches, and listings
(`Linger.Display.Listings`), whose `hidden` counts the rows it leaves out: at every state a visit
reaches (`Reached`), it attaches only to a listed target; it creates only on Enter with the cursor
on its create row, the row past those its query matches, and only a target that is not listed, not
empty, and a name a command takes (`Target.Name.Accepted`) before any `@`; Ctrl-D ends the visit on
an empty query and otherwise leaves the state as it is; every other key but Enter and the cancel key
keeps the visit going, as fzf's keys do; up and down move around the rows as a cycle; and typing a
character never makes the query match more rows; and the count of the rows left out is the sum of
the counts it names, when it names any. -/
@[expose, reducible]
def Explicit (step : State → Key → Outcome)
    (enter : State → List String → Option String → List String → List (String × String) → State)
    (relist : State → Bool → List String → List (String × String) → State)
    (matchCount : State → Nat) (L : Linger.Display.Listings) : Prop :=
  Reached step enter relist
      (fun s =>
        (∀ key target, step s key = .attach target → target ∈ s.candidates) ∧
          (∀ key target,
            step s key = .create target →
              key = .accept ∧
                s.cursor = matchCount s ∧
                target ∉ s.candidates ∧
                target ≠ "" ∧ Linger.Target.Name.Accepted ((target.splitOn "@").headD "")) ∧
          step s .deleteCharEof = (if s.query = "" then .cancel else .stay s) ∧
          (∀ key,
            (∃ next, step s key = .stay next) ∨
              key = .accept ∨ key = .cancel ∨ key = .deleteCharEof) ∧
          (∀ n k,
            (∀ i, (∃ next, step { s with cursor := i } .accept = .stay next) ↔ n ≤ i) →
              s.cursor < n ∨ n = 0 →
              press step s (List.replicate k .down) =
                  .stay (if n = 0 then s else { s with cursor := (s.cursor + k) % n }) ∧
                press step s (List.replicate k .up) =
                  .stay
                    (if n = 0 then s else { s with cursor := ((s.cursor - k : Int) % n).toNat })) ∧
          ∀ c, matchCount { s with query := s.query.push c } ≤ matchCount s) ∧
    ∀ targets,
      (L.hidden targets).2 = [] ∨ ((L.hidden targets).2.map (·.2)).sum = (L.hidden targets).1

end Linger.Selector.Picker
