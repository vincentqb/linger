module

public import Terminal.CoreSpec
public import ExactJSON.Value
public import Linger.Target.CoreSpec

public section

namespace Linger.Display.Status

inductive Attention where
  | asked
  | unread
  | none
  deriving DecidableEq, Repr

instance : Inhabited Attention := ⟨.none⟩

inductive State where
  | unknown
  | exitedBad
  | exitedOk
  | resumable
  | errored
  | working
  | paused
  | idle
  deriving DecidableEq, Repr

instance : Inhabited State := ⟨.unknown⟩

structure Status where
  attention : Attention
  state : State
  deriving Repr

instance : DecidableEq Status := fun a b =>
  if h : a.attention = b.attention ∧ a.state = b.state then
    isTrue
      (by
        cases a; cases b; simp_all)
  else
    isFalse fun e =>
      h
        (by
          subst e; exact ⟨rfl, rfl⟩)

instance : Inhabited Status := ⟨⟨.none, .unknown⟩⟩

structure Obs where
  known : Bool := true
  daemonUp : Bool := true
  exit : Option Nat := none
  progress : Option Terminal.Mediation.Progress := none
  running : Bool := false
  unseen : Bool := false
  asks : Bool := false
  deriving DecidableEq, Repr, Inhabited

@[expose]
def Attention.Is : Attention → Obs → Prop
  | .asked, o => o.asks = true
  | .unread, o => o.asks = false ∧ o.unseen = true
  | .none, o => o.asks = false ∧ o.unseen = false

@[expose]
def State.Is : State → Obs → Prop
  | .unknown, o => o.known = false
  | .exitedOk, o => o.known = true ∧ o.exit = some 0
  | .exitedBad, o => o.known = true ∧ ∃ n, o.exit = some n ∧ n ≠ 0
  | .resumable, o => o.known = true ∧ o.exit = none ∧ o.daemonUp = false
  | .errored, o => o.known = true ∧ o.exit = none ∧ o.daemonUp = true ∧ o.progress = some .error
  | .working, o =>
    o.known = true ∧
      o.exit = none ∧
      o.daemonUp = true ∧
      (o.progress = some .normal ∨
        o.progress = some .indeterminate ∨ o.progress = none ∧ o.running = true)
  | .paused, o => o.known = true ∧ o.exit = none ∧ o.daemonUp = true ∧ o.progress = some .paused
  | .idle, o =>
    o.known = true ∧ o.exit = none ∧ o.daemonUp = true ∧ o.progress = none ∧ o.running = false

@[expose]
def Is (s : Status) (o : Obs) : Prop := s.attention.Is o ∧ s.state.Is o

@[expose]
def Attention.meaning : Attention → String
  | .asked => "a bell or a notification since you looked"
  | .unread => "new lines since you looked, or an ending nobody saw"
  | .none => "nothing since you looked"

@[expose]
def State.meaning : State → String
  | .errored => "says an error stopped it"
  | .working => "says it is working"
  | .paused => "says it is paused"
  | .idle => "runs and declares nothing"
  | .exitedOk => "ended with status 0"
  | .exitedBad => "ended with a failure status or a signal"
  | .resumable => "not running, saved: attach resumes it"
  | .unknown => "no answer"

@[expose]
def State.listed : List State :=
  [.errored, .working, .paused, .idle, .exitedOk, .exitedBad, .resumable, .unknown]

@[expose]
def legendLine (glyph : Char) (meaning : String) : String := s!"{glyph}  {meaning}"

@[expose]
def State.conventional : List (State × Char) :=
  [(.exitedOk, '✓'), (.exitedBad, '✗'), (.unknown, '?'), (.errored, '!')]

@[expose]
def style : State → List Nat
  | .working => [36]
  | .unknown => [33]
  | .exitedOk => [32]
  | .exitedBad | .errored => [31]
  | .idle | .paused | .resumable => [2, 39]

@[expose]
def markStyle : Attention → Option (List Nat)
  | .asked | .unread => some [33]
  | .none => none

end Linger.Display.Status

namespace Linger.Display

@[expose]
def drawnChar (c : Char) : Char := if Target.Name.bidiControl c then '\uFFFD' else c

@[expose]
def drawnColumns (cs : List Char) : Nat := Terminal.Vt.Ref.columns (cs.map drawnChar)

end Linger.Display

namespace Linger.Display.Listing

inductive Row where
  | live (info : List (String × String))
  | stale
  | ended (status : Nat)
  | recorded (status : Nat)
  | broken
  | remote (live : Bool) (peerAttention peerStatus : String)
  | published (progress : Option Terminal.Mediation.Progress) (running unseen asks : Bool)
  deriving Repr

@[expose]
def sources : List String :=
  ["name", "attention", "status", "state", "saved", "signal", "outcome", "exit", "pid", "cmd",
    "source", "reach", "savefailed", "savelate", "description", "title", "status_text", "notice",
    "lastcmd", "lastexit", "login", "fg", "fgpid", "fgdir", "idle", "clients"]

@[expose]
def shown : List String := sources.filter fun key => !["pid", "fgpid", "login"].contains key

structure Layout where
  nameCol : Nat := 0
  widths : List Nat := []
  deriving DecidableEq, BEq, Repr, Inhabited

@[expose]
def Layout.spans (layout : Layout) : List Nat :=
  2 :: 2 :: layout.nameCol :: layout.widths.map fun w => if w = 0 then 0 else w + 2

@[expose]
def cellSources : List (List String) :=
  [["attention", "status", "state", "saved", "signal", "outcome", "exit", "pid", "cmd", "source",
      "reach", "savefailed", "savelate", "description", "title", "status_text", "notice", "lastcmd",
      "lastexit"],
    ["fg", "login", "fgpid", "pid", "cmd", "description", "title", "status_text"],
    ["fgdir", "description", "title", "status_text"], ["status", "idle"], ["clients"]]

@[expose]
def command (line : String) : String := (((line.splitOn " ").headD "").splitOn "/").getLast?.getD ""

@[expose]
def foreground (info : List (String × String)) : String :=
  if (info.lookup "fg").isSome then
    if
        (info.lookup "login").getD "" == "true" &&
          (info.lookup "fgpid").getD "" == (info.lookup "pid").getD "" then
      ""
    else (info.lookup "fg").getD ""
  else if ((info.lookup "pid").getD "").isEmpty then (info.lookup "cmd").getD "" else ""

@[expose]
def ago (seconds : Nat) : String :=
  if seconds < 60 then s!"{seconds}s"
  else
    if seconds < 3600 then s!"{seconds / 60}m"
    else if seconds < 86400 then s!"{seconds / 3600}h" else s!"{seconds / 86400}d"

@[expose]
def look (info : List (String × String)) (key : String) : String := (info.lookup key).getD ""

@[expose]
def caption (info : List (String × String)) : String :=
  if (look info "title").isEmpty then
    if (look info "status_text").isEmpty then look info "description" else look info "status_text"
  else look info "title"

@[expose]
def notice (ofAttentionName : String → Status.Attention) (info : List (String × String)) :
    String := if ofAttentionName (look info "attention") == .asked then look info "notice" else ""

@[expose]
def lastText (info : List (String × String)) : String :=
  match info.lookup "lastcmd", info.lookup "lastexit" with
  | some line, some code => s!"{line}: exit {code}"
  | some line, none => s!"{line}: ended"
  | none, some code => s!"exit {code}"
  | none, none => ""

@[expose]
def program (info : List (String × String)) : String :=
  if decide ((command (foreground info)).toList <:+: (caption info).toList) then ""
  else foreground info

@[expose]
def endingText (info : List (String × String)) : Option String :=
  match info.lookup "signal", info.lookup "outcome", info.lookup "exit" with
  | some signal, _, _ => some s!"killed by signal {signal}"
  | none, some "unknown", _ => some "outcome unknown"
  | none, _, some code => some s!"status {code}"
  | none, _, none => none

@[expose]
def stateText (ofName : String → Status.State) (info : List (String × String)) : String :=
  let st := ofName (look info "status")
  if look info "state" == "resumable" then
    if st == .exitedOk || st == .exitedBad then
      "ended" ++ ((endingText info).map (s!" ({·})")).getD ""
    else
      match info.lookup "saved", info.lookup "source", endingText info with
      | some signal, _, _ => s!"(resumable, saved by signal {signal})"
      | none, some source, _ => s!"(saved by {source})"
      | none, none, some ending => s!"(resumable, {ending})"
      | none, none, none => "(resumable)"
  else
    if st == .unknown && (look info "pid").isEmpty && (look info "cmd").isEmpty then "(busy)"
    else
      if
          (st == .exitedOk || st == .exitedBad) && (look info "state").isEmpty &&
            (look info "pid").isEmpty &&
            (look info "cmd").isEmpty then
        "ended" ++ ((endingText info).map (s!" ({·})")).getD ""
      else ""

@[expose]
def reachText (info : List (String × String)) : String :=
  match info.lookup "reach" with
  | some "older" => "(older linger)"
  | some "newer" => "(newer linger)"
  | _ => ""

@[expose]
def savesText (failed late : Bool) : String :=
  if failed then "(save failed)" else if late then "(save late)" else ""

@[expose]
def saveText (info : List (String × String)) : String :=
  savesText (look info "savefailed" == "true") (look info "savelate" == "true")

@[expose]
def only (keys : List String) (info : List (String × String)) : List (String × String) :=
  keys.filterMap fun key => (info.lookup key).map ((key, ·))

@[expose]
def captionCell (ofName : String → Status.State) (ofAttentionName : String → Status.Attention)
    (caption : String) (info : List (String × String)) : String :=
  String.intercalate "  "
    ([stateText ofName info, reachText info, saveText info, caption, notice ofAttentionName info,
          lastText info].filter
      (!·.isEmpty))

@[expose]
def dirCell (caption : String) (info : List (String × String)) : String :=
  if decide ((look info "fgdir").toList <:+: caption.toList) then "" else look info "fgdir"

@[expose]
def ageCell (ofName : String → Status.State) (info : List (String × String)) : String :=
  if ofName (look info "status") == .working then ""
  else ((look info "idle").toNat?.map ago).getD ""

@[expose]
def watchCell (info : List (String × String)) : String :=
  if (look info "clients").isEmpty || look info "clients" == "0" then ""
  else s!"+{look info "clients"}"

@[expose]
def caps : List Nat := [48, 24, 32, 4, 5]

@[expose]
def Layout.of (cells : List (String × String) → List String) (rows : List (List (String × String)))
    (capped : Bool) : Layout
    where
  nameCol :=
    rows.foldl (fun widest row => max widest (drawnColumns ((row.lookup "name").getD "").toList)) 0
  widths :=
    caps.zipIdx.map fun (cap, i) =>
      let widest :=
        rows.foldl (fun widest row => max widest (drawnColumns ((cells row).getD i "").toList)) 0
      if capped then min cap widest else widest

@[expose]
def printed (rowText : List (String × String) → List Char) (rows : List (List (String × String))) :
    List UInt8 :=
  if rows.isEmpty then "no sessions\n".toList.flatMap String.utf8EncodeChar
  else rows.flatMap fun row => (rowText row ++ ['\n']).flatMap String.utf8EncodeChar

-- \cite{ecma48}
@[expose]
def paint : List (Option (List Nat)) → List Char → List UInt8
  | _, [] => []
  | some params :: styles, c :: cs =>
    Terminal.Vt.Ref.csi params 0x6D ++ String.utf8EncodeChar c ++ Terminal.Vt.Ref.csi [0] 0x6D ++
      paint styles cs
  | none :: styles, c :: cs => String.utf8EncodeChar c ++ paint styles cs
  | [], c :: cs => String.utf8EncodeChar c ++ paint [] cs

@[expose]
def badges (ofAttention : String → Status.Attention) (ofState : String → Status.State)
    (row : List (String × String)) : List (Option (List Nat)) :=
  [Status.markStyle (ofAttention ((row.lookup "attention").getD "")), none,
    some (Status.style (ofState ((row.lookup "status").getD "")))]

@[expose]
def styled (styles : List (String × String) → List (Option (List Nat)))
    (rowText : List (String × String) → List Char) (rows : List (List (String × String))) :
    List UInt8 :=
  if rows.isEmpty then "no sessions\n".toList.flatMap String.utf8EncodeChar
  else rows.flatMap fun row => paint (styles row) (rowText row ++ ['\n'])

@[expose]
def uncolored : List Nat → List Nat
  | [] => []
  | n :: rest =>
    if n = 38 ∨ n = 48 then
      match rest with
      | 5 :: _ :: more => uncolored more
      | 2 :: _ :: _ :: _ :: more => uncolored more
      | 2 :: more => uncolored more
      | _ => []
    else
      if (30 ≤ n ∧ n ≤ 49) ∨ (90 ≤ n ∧ n ≤ 97) ∨ (100 ≤ n ∧ n ≤ 107) then uncolored rest
      else n :: uncolored rest

-- \cite{no-color}
inductive Paint where
  | plain
  | attributes
  | colors
  deriving DecidableEq, Repr

@[expose]
def Paint.of (escapes withColor : Bool) : Paint :=
  if !escapes then .plain else if withColor then .colors else .attributes

@[expose]
def Paint.keep : Paint → Option (List Nat) → Option (List Nat)
  | .plain, _ => none
  | .attributes, style =>
    style.bind fun params => if uncolored params = [] then none else some (uncolored params)
  | .colors, style => style

@[expose]
def fit (room : Nat) (cs : List Char) : List Char :=
  cs.take
    (((List.range (cs.length + 1)).filter fun n =>
          decide (drawnColumns (cs.take n) ≤ room) &&
            Terminal.Vt.Ref.cuts (cs.map drawnChar) n).foldl
      max 0)

@[expose]
def clip (room : Nat) (cs : List Char) : List Char :=
  if drawnColumns cs ≤ room then cs
  else if room = 0 then [] else ((fit (room - 1) cs).reverse.dropWhile (· == ' ')).reverse ++ ['…']

@[expose]
def padTo (width : Nat) (cs : List Char) : List Char :=
  cs ++ List.replicate (width - drawnColumns cs) ' '

@[expose]
def progressNamed : String → Option Terminal.Mediation.Progress
  | "normal" => some .normal
  | "error" => some .error
  | "indeterminate" => some .indeterminate
  | "paused" => some .paused
  | _ => none

@[expose]
def observe (info : List (String × String)) : Status.Obs where
  known := info.any fun field => (field.1 == "pid" || field.1 == "cmd") && field.2 != ""
  daemonUp := (info.lookup "saved").isNone
  exit := (info.lookup "exit").bind String.toNat?
  progress := progressNamed ((info.lookup "progress").getD "")
  running := info.lookup "running" == some "true"
  unseen := info.lookup "unseen" == some "true"
  asks := info.lookup "asks" == some "true"

inductive Field where
  | flag (value : Bool)
  | count (value : Nat)
  | text (value : String)
  deriving DecidableEq, Repr

@[expose]
def flagKeys : List String :=
  ["alt", "asks", "echo", "login", "ready", "renames", "running", "savefailed", "savelate",
    "unseen"]

@[expose]
def countKeys : List String :=
  ["behind", "build", "clients", "cols", "created", "cursorx", "cursory", "exit", "fgpid",
    "handoff", "idle", "lastexit", "lastout", "lastsave", "outseq", "pid", "rows", "saved",
    "signal", "wire"]

@[expose]
def Field.of (key value : String) : Option Field :=
  if key ∈ flagKeys then
    if value = "true" then some (.flag true)
    else if value = "false" then some (.flag false) else none
  else if key ∈ countKeys then value.toNat?.map .count else some (.text value)

@[expose]
def Field.render : Field → String
  | .flag value => if value then "true" else "false"
  | .count value => toString value
  | .text value => value

instance : ExactJSON.ToValue Field where
  toValue
    | .flag value => .boolean value
    | .count value => .integer value
    | .text value => .string value

instance : ExactJSON.FromValue Field where
  fromValue?
    | .boolean value => .ok (.flag value)
    | .integer value => if 0 ≤ value then .ok (.count value.toNat) else .error "a count below 0"
    | .string value => .ok (.text value)
    | _ => .error "a field that is not a flag, a count or text"

abbrev Record : Type := Std.ExtTreeMap String Field

@[expose]
def depth : Nat := 64

@[expose]
def Record.add (record : Record) (field : String × String) : Record :=
  match Field.of field.1 field.2 with
  | some read => record.insertIfNew field.1 read
  | none => record

@[expose]
def Record.ofRow (row : List (String × String)) : Record := row.foldl Record.add ∅

@[expose]
def Record.fields (record : Record) : List (String × String) :=
  record.toList.map fun field => (field.1, field.2.render)

@[expose]
def Record.text? (record : Record) (key : String) : Option String :=
  match record[key]? with
  | some (.text value) => some value
  | _ => none

@[expose]
def Record.key (record : Record) : String := (record.text? "name").getD ""

end Linger.Display.Listing

namespace Linger.Display

@[expose]
def Printable (c : Char) : Prop :=
  0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)

instance Printable.decidable (c : Char) : Decidable (Printable c) :=
  inferInstanceAs (Decidable (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)))

@[expose]
def Drawable (c : Char) : Prop := Printable c ∧ Target.Name.bidiControl c = false

instance Drawable.decidable (c : Char) : Decidable (Drawable c) :=
  inferInstanceAs (Decidable (Printable c ∧ Target.Name.bidiControl c = false))

@[expose]
def drawnText (textChar : Char → Char) (c : Char) : Char := drawnChar (textChar c)

@[expose]
def digits (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (0x30 + n)] else digits (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]
termination_by n
decreasing_by omega

inductive Piece where
  | text (c : Char)
  | lf
  | cr
  | tab
  | csi (priv : Bool) (params : List Nat) (final : UInt8)
  | title (cs : List Char)
  | esc (final : UInt8)
  | ascii (g1 : Bool)
  | shiftIn
  | shapeDefault
  | shapeOwn
  | notify (cs : List Char)
  | unlink
  | colourReset (code : Nat)
  | marked (marker : UInt8) (params : List Nat) (final : UInt8)
  deriving DecidableEq, Repr

@[expose]
def Piece.bytes : Piece → List UInt8
  | .text c => String.utf8EncodeChar c
  | .lf => [0x0A]
  | .cr => [0x0D]
  | .tab => [0x09]
  | .csi priv params final =>
    [0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++
      ((params.map digits).intersperse [0x3B]).flatten ++
      [final]
  | .title cs => [0x1B, 0x5D, 0x32, 0x3B] ++ cs.flatMap String.utf8EncodeChar ++ [0x07]
  | .esc final => [0x1B, final]
  | .ascii g1 => [0x1B, if g1 then 0x29 else 0x28, 0x42]
  | .shiftIn => [0x0F]
  | .shapeDefault => [0x1B, 0x5B, 0x30, 0x20, 0x71]
  | .shapeOwn => [0x1B, 0x5B, 0x37, 0x20, 0x71]
  | .notify cs => [0x1B, 0x5D, 0x39, 0x3B] ++ cs.flatMap String.utf8EncodeChar ++ [0x1B, 0x5C]
  | .unlink => [0x1B, 0x5D, 0x38, 0x3B, 0x3B, 0x1B, 0x5C]
  | .colourReset code => [0x1B, 0x5D] ++ digits code ++ [0x1B, 0x5C]
  | .marked marker params final =>
    [0x1B, 0x5B, marker] ++ ((params.map digits).intersperse [0x3B]).flatten ++ [final]

@[expose]
def Piece.Ok : Piece → Prop
  | .text c => Printable c
  | .csi priv params final =>
    (priv = false ∧
        (final = 0x6D ∨
          final = 0x48 ∨
          final = 0x72 ∨
          (final = 0x4A ∧ ∀ n ∈ params, n ≤ 2) ∨ final = 0x47 ∨ (final = 0x67 ∧ params = [3]))) ∨
      final = 0x6C ∨
      (final = 0x68 ∧ priv = true ∧ ∀ n ∈ params, n ∈ [7, 25, 1049, 2004, 2026]) ∨
      (final = 0x57 ∧ priv = true ∧ params = [5])
  | .title cs | .notify cs => ∀ c ∈ cs, Printable c
  | .esc final => final = 0x5C ∨ final = 0x3E ∨ final = 0x48
  | .colourReset code => code ∈ [104, 110, 111, 112]
  | .marked marker params final =>
    marker = 0x3E ∧ params = [4] ∧ final = 0x6D ∨ marker = 0x3C ∧ params.length = 1 ∧ final = 0x75
  | .lf | .cr | .tab | .ascii _ | .shiftIn | .shapeDefault | .shapeOwn | .unlink => True

@[expose]
def Clean (bytes : List UInt8) : Prop :=
  ∃ pieces : List Piece, (∀ p ∈ pieces, p.Ok) ∧ pieces.flatMap Piece.bytes = bytes

@[expose]
def Piece.chars : Piece → List Char
  | .text c => [c]
  | .title cs | .notify cs => cs
  | _ => []

@[expose]
def Piece.Drawn (p : Piece) : Prop := p.Ok ∧ ∀ c ∈ p.chars, Target.Name.bidiControl c = false

@[expose]
def Drawn (bytes : List UInt8) : Prop :=
  ∃ pieces : List Piece, (∀ p ∈ pieces, p.Drawn) ∧ pieces.flatMap Piece.bytes = bytes

@[expose]
def noticeText (name notice : String) : List Char :=
  (Terminal.Title.shown s!"{name}: {if notice.isEmpty then "bell" else notice}").map drawnChar

@[expose]
def sgrParameter (b : UInt8) : Bool := (0x30 ≤ b && b ≤ 0x39) || b == 0x3B

@[expose]
def unstyled : List UInt8 → List UInt8
  | [] => []
  | [b] => [b]
  | b :: c :: rest =>
    if b = 0x1B ∧ c = 0x5B ∧ (rest.dropWhile sgrParameter).head? = some 0x6D then
      unstyled (rest.dropWhile sgrParameter).tail
    else b :: unstyled (c :: rest)
termination_by bytes => bytes.length
decreasing_by
  all_goals simp_wf
  · have := (List.dropWhile_suffix sgrParameter (l := rest)).length_le
    omega

@[expose]
def View.needs : Status.Attention → Nat
  | .asked => 0
  | .unread => 1
  | .none => 2

@[expose]
def View.lifecycle : Status.State → Nat
  | .errored | .working | .paused | .idle => 0
  | .resumable => 1
  | .exitedOk | .exitedBad => 2
  | .unknown => 3

end Linger.Display

namespace Linger.Display.Title

@[expose]
def composed (session application summary : String) (capacity : Nat) : String :=
  let name := Target.Name.shown session
  let suffix := if summary.isEmpty then "" else " · " ++ summary
  let shown :=
    String.ofList
      (Terminal.Vt.Ref.glyphsWithin (fun _ => 1) (capacity - name.length - suffix.length - 3)
        (application.toList.map drawnChar))
  name ++ (if shown.isEmpty then "" else " · " ++ shown) ++ suffix

@[expose]
def attention (summary : String) (failed late : Bool) : String :=
  " ".intercalate ([Listing.savesText failed late, summary].filter (!·.isEmpty))

end Linger.Display.Title

namespace Linger.Display.View

@[expose]
def runs : List Char → List (List Char)
  | [] => []
  | c :: cs =>
    if c.isDigit then (c :: cs.takeWhile Char.isDigit) :: runs (cs.dropWhile Char.isDigit)
    else [c] :: runs cs
termination_by cs => cs.length
decreasing_by
  · have := (List.dropWhile_sublist (l := cs) Char.isDigit).length_le
    simp only [List.length_cons]
    omega
  · simp

@[expose]
def value (digits : List Char) : Nat := digits.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

@[expose]
def code (run : List Char) : List Nat :=
  if run.head?.any Char.isDigit then 0x30 :: value run :: run.length :: run.map Char.toNat
  else run.map Char.toNat

@[expose]
def key (name : String) : List Nat := (runs name.toList).flatMap code

@[expose]
def before (a b : String) : Bool := decide (key a < key b)

end Linger.Display.View

namespace Linger.Display

structure Statuses where
  classify : Status.Obs → Status.Status
  mark : Status.Attention → Char
  icon : Status.State → Char
  legend : List String
  summary : List Status.Attention → String
  attentionName : Status.Attention → String
  ofAttentionName : String → Status.Attention
  name : Status.State → String
  ofName : String → Status.State

@[expose]
def Statuses.ofRow (S : Statuses) : Listing.Row → Status.Status
  | .live info => S.classify (Listing.observe info)
  | .stale => S.classify { daemonUp := false }
  | .ended status => S.classify { daemonUp := false, exit := some status, unseen := true }
  | .recorded status => S.classify { daemonUp := false, exit := some status }
  | .broken => S.classify { known := false }
  | .published progress running unseen asks => S.classify { progress, running, unseen, asks }
  | .remote live attention status =>
    ⟨S.ofAttentionName attention,
      if live = true ∨ S.ofName status = .exitedOk ∨ S.ofName status = .exitedBad then
        S.ofName status
      else .resumable⟩

structure Listings : Type 1 where
  rowFields : String → List (String × String) → List (String × String)
  rowStatus : Listing.Row → Status.Status
  terminalListing : Listing.Paint → Option Nat → List (List (String × String)) → List UInt8
  rowText : Option Nat → Listing.Layout → List (String × String) → List Char
  columns : Listing.Layout → List (String × String) → List (List Char)
  cells : List (String × String) → List String
  caption : List (String × String) → String
  program : List (String × String) → String
  porcelain : List (List (String × String)) → String
  sort : {α : Type} → (α → Status.Status) → List α → List α
  before : String → String → Bool
  hidden : List String → Nat × List (String × Nat)
  compose : String → String → String → Nat → String
  attention : String → Bool → Bool → String
  announce : Nat → List (String × Nat) → List (String × Option Nat) → String → List String
  notification : String → String → List UInt8
  held :
    (List (String × String) → Status.Status) →
      Option (List (String × Status.Attention)) →
      List (List (String × String)) → List (String × Status.Attention)

end Linger.Display
