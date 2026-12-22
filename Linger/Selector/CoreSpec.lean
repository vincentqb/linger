module

public import Linger.Display.CoreSpec
public import Linger.Os.CoreSpec
public import Linger.Target.CoreSpec
public import Input.CoreSpec
public import Fuzzy.CoreSpec

public section

/-! # What selector headlines are stated in

The actions the selector takes and the keys a person presses that request them, as a line editor
and fzf bind them, the state of one selection visit, the listing it shows, what one action leads
to and what keys pressed in order lead to, the events its listings follow: which of them query
remote hosts, the states a visit reaches, what the chooser does at each of them, and what its
frames show. The wrong parts the kills put in place of linger's are in
`Linger.Selector.CoreSpec.Wrong`. -/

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

/-- The selector's fixed bindings, of the keys the `input` package's decoder reports, which reports
physical events without deciding which actions they request. A key means what it means in a line
editor and in fzf, and nothing of linger's own: Ctrl-L clears and redraws the screen, which for a
view of live sessions also lists them again, remote hosts included (`refresh`); Ctrl-D deletes the
character under the cursor and on an empty line ends the input (`deleteCharEof`); Ctrl-R, a
reverse history search there, which the chooser has no history for, does nothing. Unbound control
bytes have no action. -/
@[expose]
def Key.ofInput : Input.Key → Option Key
  | .text char => some (.text char)
  | .control byte =>
    match byte with
    | 21 => some .clear
    | 16 => some .up
    | 14 => some .down
    | 12 => some .refresh
    | 3 => some .cancel
    | 4 => some .deleteCharEof
    | _ => none
  | .backspace => some .backspace
  | .tab | .down => some .down
  | .enter => some .accept
  | .escape => some .cancel
  | .up => some .up
  | .home => some .first
  | .end => some .last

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

/-- **The row of a target** in a snapshot: the first of its records whose `name` is the target, or
the target's name alone; a status it does not hold stays unknown. -/
@[expose]
def rowOf (snapshot : Snapshot) (target : String) : List (String × String) :=
  (snapshot.records.find? fun record => record.lookup "name" == some target).getD [("name", target)]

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

/-! ## The rows a state shows, what each key does, and what takes the terminal and gives it back -/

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

/-- What a chooser sets on the alternate screen it draws on, in the standard sequences that say it:
the left and right margins off (DECRST 69), which a program may have left and which would confine
the rows it draws, as neither DECSC nor DECSET 1049 saves them; the end of a hyperlink (OSC 8 with
no parameters and no URI, ended by ST), on the alternate screen, which keeps the pen and with it a
hyperlink a program left open, so that no row it draws is linked; the scroll region the whole
screen (DECSTBM with no parameters, `CSI r`, which every terminal reads as the whole screen, as
`Terminal.Render.leaveAnsi` writes it, where tmux 3.8 reads the explicit bottom of `CSI 0 ; 0 r`
as 1 and refuses the region), ASCII designated in G0 and G1 (`ESC ( B`, `ESC ) B`) and G0 shifted
in (SI), the cursor hidden (DECRST 25) and bracketed paste on (DECSET 2004). -/
@[expose]
def canvas : List Terminal.Render.Write :=
  [.csi true [69] [] 0x6C, .unlink, .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42,
    .control 0x0F, .csi true [25] [] 0x6C, .csi true [2004] [] 0x68]

/-- **What a chooser writes as it takes the terminal**, in the standard sequences that say it:
input quiet (`Terminal.Render.inputQuiet`), mouse and focus reports and the keypad's application
mode off, xterm's modifyOtherKeys the person's own and kitty's keyboard flags popped, on the screen
it takes, whatever a previous occupant of the terminal left there; the alternate screen, the cursor
saved as DECSC saves it, with its character sets (DECSET 1049); kitty's keyboard flags popped there
too (`Terminal.Keys.pop`), since kitty keeps a stack of them on each screen, so that keys arrive as
legacy bytes on both (`Terminal.Keys.Quiets`); and what it sets on that screen to draw on
(`canvas`). Its first byte, an ESC, abandons any sequence or string a program left open, as xterm
reads it, so it begins with no CAN. tmux 3.8 ends a DCS only at ST, taking every other byte into
it, CAN, SUB and ESC among them, so after a DCS a program left open it shows nothing of the
takeover; a leading ST would end the DCS there, but xterm would then dispatch the string cut short,
so the takeover leads with the ESC. -/
@[expose]
def takeover : List Terminal.Render.Write :=
  Terminal.Render.inputQuiet ++ .csi true [1049] [] 0x68 :: Terminal.Keys.pop :: canvas

/-- **What a chooser writes as it gives the terminal back**, in the standard sequences that say
it: every attribute off (SGR 0), bracketed paste off (DECRST 2004), the cursor shown (DECSET 25)
and the main screen, the cursor where it was before the chooser took the terminal (DECRST
1049). It leaves the whole screen as the scroll region, the one the takeover set, which DECRST
1049 keeps: DECSC and DECRC save and restore no margins, so a region a program set before the
takeover could be given back only by asking the terminal for it (DECRQSS), which linger does not
do. -/
@[expose]
def handback : List Terminal.Render.Write :=
  [.csi false [0] [] 0x6D, .csi true [2004] [] 0x6C, .csi true [25] [] 0x68,
    .csi true [1049] [] 0x6C]

/-! ## What a frame shows -/

/-- Remote rows are named `name@host`. A local session name never contains `@`
(`Name.okChar`), so the character partitions every listing's rows. -/
@[expose]
def remoteTarget (target : String) : Bool := target.toList.contains '@'

/-- What a header says of the remote rows `snapshot` holds, when it holds any and `remoteAge`
gives how many seconds ago the listing that fetched them started: that age, in the format a row
gives the time since its session last printed (`Listing.ago`), after `remote`, the word linger
names other hosts' sessions with. A remote row's status is the one its host reported then. -/
@[expose]
def ageParts (snapshot : Snapshot) (remoteAge : Option Nat) : List String :=
  match remoteAge with
  | some seconds =>
    if snapshot.candidates.any remoteTarget then [s!"remote {Linger.Display.Listing.ago seconds}"]
    else []
  | none => []

/-- The listed targets a state's query finds, by name or by description (`finds`), in the
listing's order: the listed rows of `rows`, which the query line counts. -/
@[expose]
def matching (s : State) : List String :=
  s.candidates.filter fun target =>
    finds s.query target || finds s.query ((s.descriptions.lookup target).getD "")

/-- What a header says once a listing has loaded, given statuses (`Display.Statuses`): `linger`,
the visit's labels, how many rows the listing holds and, when it says anything, the attention
summary of their statuses. -/
@[expose]
def headerParts (S : Linger.Display.Statuses) (labels : List String)
    (statuses : List Linger.Display.Status.Status) : List String :=
  "linger" :: labels ++
    toString statuses.length ::
      if (S.summary (statuses.map (·.attention))).isEmpty then []
      else [S.summary (statuses.map (·.attention))]

/-- The text of a row, given listings (`Display.Listings`) and the fields of a listed target's row
in a snapshot: a listed target's row as the listing gives its text in `layout`, and the creation
row as `+ Create` and its target. -/
@[expose]
def itemText (L : Linger.Display.Listings) (row : Snapshot → String → List (String × String))
    (snapshot : Snapshot) (layout : Linger.Display.Listing.Layout) : Item → List Char
  | .existing target => L.rowText none layout (row snapshot target)
  | .create target => s!"+ Create {target}".toList

/-- A text's characters, each in the style the SGR parameters `params` select. -/
@[expose]
def inStyle (params : List Nat) (text : List Char) : List (Char × List Nat) :=
  text.map fun c => (c, params)

/-- A row's characters in the styles of its first characters, in order, as `Display.Listing.paint`
paints a listing's row: each character in the style its place gives, if any, and the rest in none.
-/
@[expose]
def withStyles : List (Option (List Nat)) → List Char → List (Char × List Nat)
  | _, [] => []
  | style :: styles, c :: cs => (c, style.getD []) :: withStyles styles cs
  | [], c :: cs => (c, []) :: withStyles [] cs

/-- The styles of a row's first characters, given statuses and the fields of a listed target's row
in a snapshot: a listed target's badges in their styles, as `ls` prints them
(`Display.Listing.badges`), and none for the creation row. -/
@[expose]
def itemStyles (S : Linger.Display.Statuses) (row : Snapshot → String → List (String × String))
    (snapshot : Snapshot) : Item → List (Option (List Nat))
  | .existing target =>
    Linger.Display.Listing.badges S.ofAttentionName S.ofName (row snapshot target)
  | .create _ => []

/-- **Whether a query matches a row's character**, given an aligner and the fields of a listed
target's row in a snapshot, of a query, a row and a character's place in the row's text: of a
listed target's row, a character of its name, which its text holds from the fifth character on,
after the badges and their blanks, where `align query target` marks the target's character in
that place of the name; of the creation row, none. -/
@[expose]
def itemMarked (align : String → String → Option Fuzzy.Alignment)
    (row : Snapshot → String → List (String × String)) (snapshot : Snapshot) (query : String) :
    Item → Nat → Bool
  | .existing target, i =>
    4 ≤ i && i - 4 < (((row snapshot target).lookup "name").getD "").toList.length &&
      (((align query target).map (·.marks)).getD []).getD (i - 4) false
  | .create _, _ => false

/-- **The underline a row's characters draw**, of each character with whether the query matches
it: each character underlined where the query matches it or a character after it that joins its
glyph as the terminal's reference types the row's text after a blank (`Terminal.Vt.Ref.cuts`), a
mark or a flag's second regional indicator, since such a character has no cell of its own and
draws in its glyph's. It states what the picker draws (`emphasizeCells`): a matched character that
joins a glyph underlines the glyph. -/
@[expose]
def carried (marked : List (Char × Bool)) : List (Char × Bool) :=
  marked.mapIdx fun i cm =>
    (cm.1,
      cm.2 ||
        ((List.range' (i + 1) (marked.length - (i + 1))).takeWhile fun j =>
              !Terminal.Vt.Ref.cuts (marked.map (·.1)) j).any
          fun j => (marked.getD j (' ', false)).2)

/-- **Each line of a frame**, each character with the SGR parameters of its style, on a terminal
`rowCount` rows tall, at least one, given statuses, listings, the fields of a listed target's row
in a snapshot and an aligner, of a state, the snapshot shown, each
target's status, whether a listing has loaded, the paint of its rows' badges
(`Display.Listing.Paint`), whether it shows a saved tmux session, and the age of the remote rows,
if any. From seven rows: the header,
which says `linger` and the visit's labels (`tmux save`, or `read-only` when the visit offers no
creation) and, once a listing has loaded, how many rows it holds, their attention summary
(`headerParts`) and how old the remote rows are (`ageParts`), joined with ` · `; then a saved
session's source and when it was saved, as many as the rows allow; and a blank line. From two
rows: the query line, `›` and the query with how many listed targets it finds (`matching`), or,
while it is empty, what one may type to find; and from six rows a blank line. Then, before the
first listing loads, that it is loading; with no row to choose (`rows`), that none matches; and
otherwise a window of the rows that ends at the cursor's, the cursor's marked `▸`, each row's text
(`itemText`) in the snapshot's layout, or in one its rows take as drawn
(`Display.Listing.Layout.of`, `Display.drawnColumns`), with a last line that counts the matching
rows the window leaves out and names their groups (`Display.Listings.hidden`) when it cannot show
them all. From three rows: the keys, with what Enter does to the row under the cursor, after a
blank line from six rows. At most one line for each row of the terminal. A saved session's lines,
the query's count, what one may type, the loading and the no-match lines, the window's last line
and the keys are faint (SGR 2), and the row under the cursor is in reverse video (SGR 7), whatever
the paint; each row's first characters are in the styles of its badges (`itemStyles`) as the paint
keeps them (`Display.Listing.Paint.keep`), as `ls` paints them; and each character of a row's name
that the query matches, as the aligner marks it (`itemMarked`), is underlined (SGR 4, after its
other parameters), and so is each character of a glyph a matched character joins, which has no
cell of its own (`carried`): what the picker draws (`emphasizeCells`), a matched character that
joins a glyph underlining the glyph. -/
@[expose]
def lines (S : Linger.Display.Statuses) (L : Linger.Display.Listings)
    (row : Snapshot → String → List (String × String))
    (align : String → String → Option Fuzzy.Alignment) (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (rowCount : Nat) : List (List (Char × List Nat)) :=
  let height := max 1 rowCount
  let layout :=
    snapshot.layout.getD
      (Linger.Display.Listing.Layout.of L.cells (snapshot.candidates.map (row snapshot)) true)
  let labels := if savedTmux then ["tmux save"] else if state.allowCreate then [] else ["read-only"]
  let title : List (List (Char × List Nat)) :=
    if height ≥ 7 then
      let header :=
        "  " ++
          String.intercalate " · "
            (if loaded then
              headerParts S labels (snapshot.candidates.map statusOf) ++ ageParts snapshot remoteAge
            else "linger" :: labels)
      let globals := snapshot.records.takeWhile fun record => (record.lookup "name").isNone
      let metadata : List String :=
        if savedTmux then
          (globals.flatMap fun record =>
                record.filterMap fun field =>
                  match field with
                  | ("source", value) => some s!"  source  {value}"
                  | ("saved", value) => some s!"  saved   {value}"
                  | _ => none).take
            (height - 7)
        else []
      [inStyle [] header.toList] ++ metadata.map (fun text => inStyle [2] text.toList) ++ [[]]
    else []
  let query : List (List (Char × List Nat)) :=
    if height > 1 then
      let placeholder :=
        if savedTmux then "Find a saved pane"
        else if state.allowCreate then "Find or create a session" else "Find a session"
      let line :=
        if state.query.isEmpty then inStyle [] "  › ".toList ++ inStyle [2] placeholder.toList
        else
          inStyle [] ("  › ".toList ++ state.query.toList) ++
            inStyle [2] s!" {(matching state).length}".toList
      [line] ++ if height ≥ 6 then [[]] else []
    else []
  let footerRows := if height ≥ 6 then 2 else if height > 2 then 1 else 0
  let slots := max 1 (height - (title.length + query.length) - footerRows)
  let body : List (List (Char × List Nat)) :=
    if !loaded then
      [inStyle [2] (if savedTmux then "  Loading saved panes…" else "  Loading sessions…").toList]
    else
      if (rows state).isEmpty then
        [inStyle [2]
            (if savedTmux then "  No matching saved panes"
              else
                if state.allowCreate then "  No valid target" else "  No matching sessions").toList]
      else
        let summarize := slots ≥ 2 && (rows state).length > slots
        let shown := if summarize then slots - 1 else slots
        let start := state.cursor + 1 - shown
        let window :=
          (((rows state).drop start).take shown).zipIdx start |>.map fun (item, index) =>
            let chosen : List Nat := if index == state.cursor then [7] else []
            let text := itemText L row snapshot layout item
            inStyle chosen (if index == state.cursor then "  ▸ " else "    ").toList ++
              ((withStyles ((itemStyles S row snapshot item).map paint.keep) text).zip
                    (carried
                      (text.mapIdx fun i c =>
                        (c, itemMarked align row snapshot state.query item i)))).map
                fun ((c, params), (_, underlined)) =>
                (c, chosen ++ params ++ if underlined then [4] else [])
        let left :=
          ((rows state).take start ++ (rows state).drop (start + shown)).filterMap fun item =>
            match item with
            | .existing target => some target
            | .create _ => none
        let (count, named) := L.hidden left
        let summary :=
          s!"    … {count} more" ++
            if named.isEmpty then ""
            else ": " ++ String.intercalate " · " (named.map fun (key, n) => s!"{key} {n}")
        window ++ if summarize && !left.isEmpty then [inStyle [2] summary.toList] else []
  let footer : List (List (Char × List Nat)) :=
    if height > 2 then
      let action :=
        if !loaded then "  Type to search"
        else
          match (rows state)[state.cursor]? with
          | some (.existing _) =>
            if savedTmux then "  ↵ import / attach"
            else if state.allowCreate then "  ↵ attach" else "  ↵ view"
          | some (.create _) => "  ↵ create"
          | none => if state.allowCreate then "  Type a valid name" else "  Type to search"
      let keys :=
        s!"{action}  ·  ↑↓ move  ·  {if savedTmux then "" else "^L refresh  ·  "}esc / ^C quit"
      (if height ≥ 6 then [[]] else []) ++ [inStyle [2] keys.toList]
    else []
  (title ++ query ++ body ++ footer).take height

/-- A character as a frame shows it: itself when a terminal draws it as it is written
(`Display.Drawable`), printable and no bidirectional control, and `?` otherwise. -/
@[expose]
def shownChar (c : Char) : Char := if Linger.Display.Drawable c then c else '?'

/-- The attribute an SGR parameter selects alone, if any: the one ECMA-48 numbers so
(`Terminal.Vt.Ref.Sgr.params`), of every attribute but a palette color and a direct one, which
take three parameters and five. -/
@[expose]
def attributeOf (n : Nat) : Option Terminal.Vt.Ref.Sgr :=
  ([.reset, .bold, .faint, .italic, .underline, .inverse, .conceal, .doubleUnderline,
          .notUnderlined, .reveal, .fg8 0, .fg8 1, .fg8 2, .fg8 3, .fg8 4, .fg8 5, .fg8 6, .fg8 7,
          .bg8 0, .bg8 1, .bg8 2, .bg8 3, .bg8 4, .bg8 5, .bg8 6, .bg8 7, .fgDefault, .bgDefault] :
        List Terminal.Vt.Ref.Sgr).find?
    fun a => a.params == [n]

/-- **The pen a style puts in effect** after a reset, of its SGR parameters in order: the attribute
each selects (`attributeOf`) applied as a terminal applies it (`Terminal.Vt.Ref.Sgr.apply`), and a
parameter that selects none ignored. -/
@[expose]
def penOf (params : List Nat) : Terminal.Vt.Pen :=
  (params.filterMap attributeOf).foldl Terminal.Vt.Ref.Sgr.apply {}

/-- **The cells a line's characters make**, each in the pen of its style (`penOf`), added to
`cells`, the cells so far, last first: each character as a frame shows it (`shownChar`), a cell of
its own when it takes a column as the emulator's reference measures it (`Terminal.Vt.Ref.width`),
and a mark of the cell before it when it takes none, dropped when no cell is before it. -/
@[expose]
def textCells : List Terminal.Vt.Cell → List (Char × List Nat) → List Terminal.Vt.Cell
  | cells, [] => cells
  | cells, (raw, params) :: rest =>
    if Terminal.Vt.Ref.width (shownChar raw) == 0 then
      match cells with
      | last :: before =>
        textCells ({ last with marks := last.marks ++ [shownChar raw] } :: before) rest
      | [] => textCells [] rest
    else textCells ({ base := shownChar raw, pen := penOf params } :: cells) rest

/-- **The row a line shows** on a terminal `cols` wide: the glyphs of its characters' cells
(`textCells`, `Terminal.Vt.Ref.glyphsOf`), as many as fit within `cols - 1` columns, laid out as
the emulator's reference lays glyphs out (`Terminal.Vt.Ref.placeFrom`), the columns after the last
that fits blank, so that the last column stays blank, then blank cells in the default pen to the
width. -/
@[expose]
def lineRow (cols : Nat) (line : List (Char × List Nat)) : Terminal.Vt.Row :=
  let cells :=
    Terminal.Vt.Ref.placeFrom (cols - 1) 0 (Terminal.Vt.Ref.glyphsOf (textCells [] line).reverse)
  (cells ++ List.replicate (cols - cells.length) ({} : Terminal.Vt.Cell)).toArray

end Linger.Selector.Picker

namespace Linger.Selector

/-- **What a chooser is made of**: how it steps on an action and which action each key a person
presses requests, enters with its first listing and lists its rows again, counts the rows its query
matches, paints a frame and each of its rows and updates the rows one frame paints to another's,
decides when a listing queries remote hosts, takes the terminal and gives it back, reads a listing
and the fields of a listed target's row, keeps the rows a listing found no answer for, and takes a
listing by how it answered. -/
structure Machine where
  /-- What one action does to a visit's state: a next state, or a decision for the executor. -/
  step : Picker.State → Key → Picker.Outcome
  /-- The action a key a person presses requests, if any, of the key the terminal's decoder
  reports. -/
  keyOf : Input.Key → Option Key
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
  loaded, the paint of its rows' badges, as a listing's (`Display.Listing.Paint`), whether it shows
  a saved tmux session, the age of the remote rows, if any, and the terminal's columns and rows. -/
  frame :
    Picker.State →
      Picker.Snapshot →
      (String → Display.Status.Status) →
      Bool → Display.Listing.Paint → Bool → Option Nat → Nat → Nat → List UInt8
  /-- Each row of a frame as its own paint, of the same. -/
  frameRows :
    Picker.State →
      Picker.Snapshot →
      (String → Display.Status.Status) →
      Bool → Display.Listing.Paint → Bool → Option Nat → Nat → Nat → List (List UInt8)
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
  /-- Whether the chooser takes a listing that ended with this exit status as a listing to show, of
  whether the listing asked remote hosts. -/
  takes : Bool → UInt32 → Bool

end Linger.Selector

namespace Linger.Selector.Picker

/-- **The chooser does only what one asks of it**, given its parts (`Selector.Machine`), how it
steps on an action, which action each key a person presses requests, enters with its first listing,
lists its rows again, counts the rows its query matches and takes a listing by how it answered, and
listings (`Linger.Display.Listings`), whose `hidden` counts the rows it leaves out: at
every state a visit reaches (`Reached`), it attaches only to a listed target; it creates only on
Enter with the cursor on its create row, the row past those its query matches, and only a target
that is not listed, not empty, and a name a command takes (`Target.Name.Accepted`) before any `@`;
Ctrl-D ends the visit on an empty query and otherwise leaves the state as it is; every other key but
Enter and the cancel key keeps the visit going, as fzf's keys do; up and down move around the rows
as a cycle; the count of the rows its query matches is how many listed targets the query finds
(`matching`), and typing a character never makes the query match more rows; and each key does
what fzf's and readline's keys do (`onKey`), over the rows the state shows (`rows`); the count of
the rows left out is the sum of the counts it names, when it names any; and the chooser takes the
terminal with the standard sequences that turn mouse and focus reports and the keypad's application
mode off and quiet the keys, switch to the alternate screen, saving the cursor, and quiet the keys
there, turn the left and right margins off, end a hyperlink there, make the whole screen the scroll
region, designate ASCII in G0 and G1 and shift G0 in, hide the cursor and turn bracketed paste on
(`takeover`), and gives it back with the standard sequences that turn every attribute and
bracketed paste off, show the cursor and return to the main screen (`handback`); and each key a
person presses requests the action a line editor and fzf bind it to (`Key.ofInput`); and it takes
as a listing one that answered `done`, and one that asked remote hosts and answered `notDone`, as
`ls -r` answers when a host listed nothing, so that it shows what the other hosts listed and never
fails because one host sleeps, and fails on every other answer. -/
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
          (Sel.matchCount s = (matching s).length ∧
            ∀ c, Sel.matchCount { s with query := s.query.push c } ≤ Sel.matchCount s) ∧
          ∀ key, Sel.step s key = onKey s key) ∧
    (∀ targets,
      (L.hidden targets).2 = [] ∨ ((L.hidden targets).2.map (·.2)).sum = (L.hidden targets).1) ∧
    Sel.enterAnsi = takeover.flatMap Terminal.Render.Write.bytes ∧
    Sel.exitAnsi = handback.flatMap Terminal.Render.Write.bytes ∧
    Sel.keyOf = Key.ofInput ∧
    ∀ (remote : Bool) (status : UInt32),
      Sel.takes remote status =
        (status == Linger.Os.Answer.standard .done ||
          remote && status == Linger.Os.Answer.standard .notDone)

/-- **Each frame shows what the chooser's state says**, given its parts (`Selector.Machine`), which
paint a frame and give the fields of a listed target's row, the terminals it draws on (`ready`),
how such a terminal takes bytes and shows a row and its size, statuses (`Display.Statuses`), whose
summary a header gives and whose words a row's badges take their styles from, listings
(`Display.Listings`), which give a row's text and cells and count the rows a window leaves out, and
an aligner, which marks the characters of a target a query matches: at
every state, written over a ready terminal, a frame leaves each of the terminal's rows showing the
row of that line of `lines` (`lineRow`), each cell in the pen of its style, or a blank row past the
last line: the header, the query and how many targets it finds, the rows around the cursor with the
cursor's marked and in reverse video, what the window leaves out, and the keys, the chrome faint,
each row's badges in their styles as the frame's paint keeps them and the characters of its name
the query matches underlined. -/
@[expose, reducible]
def Shows {T : Type} (Sel : Machine) (ready : T → Prop) (feed : T → List UInt8 → T)
    (getRow : T → Nat → Terminal.Vt.Row) (colCount rowCount : T → Nat) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (align : String → String → Option Fuzzy.Alignment) : Prop :=
  ∀ (s : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
    (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
    (remoteAge : Option Nat) (v : T),
    ready v →
      ∀ y < rowCount v,
        getRow
            (feed v
              (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge (colCount v)
                (rowCount v)))
            y =
          lineRow (colCount v)
            ((lines S L Sel.row align s snapshot statusOf loaded paint savedTmux remoteAge
                  (rowCount v)).getD
              y [])

end Linger.Selector.Picker
