module

public import Linger.Selector.CoreSpec
public import Terminal.CoreSpec.Ops
public import Terminal.CoreSpec.Classes

public section

namespace Linger.Selector.Picker

@[expose, reducible]
def Taken {V : Type} (T : Terminal.Ops V) (v : V) : Prop :=
  Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable v ∧
    (T.getModes v).insert = false ∧ (T.getModes v).wrap = true

@[expose, reducible]
def Ready {V : Type} (T : Terminal.Ops V) (v : V) : Prop :=
  Taken T v ∧
    T.atBoundary v = true ∧
    (T.stick v).top = 0 ∧
    (T.stick v).bot = T.rowCount v - 1 ∧ (T.stick v).g0 = false ∧ (T.stick v).g1 = false

@[expose, reducible]
def Readies {V : Type} (T : Terminal.Ops V) (Sel : Machine) : Prop :=
  ∀ v, Taken T v → Ready T (T.feed v Sel.enterAnsi)

@[expose, reducible]
def Rest {V : Type} (T : Terminal.Ops V) (v : V) :
    Nat × Nat × Terminal.Vt.Modes × Terminal.Vt.Sticky × String × Bool :=
  (T.colCount v, T.rowCount v, T.getModes v, T.stick v, T.windowTitle v, T.atBoundary v)

@[expose]
def Draws : Terminal.Vt.Ref.Seq → Prop
  | .print _ | .format _ | .cr | .lf | .cup _ _ | .cha _ | .sgr _ => True
  | _ => False

@[expose]
def Marked : Nat → List Terminal.Stream.Token → Prop
  | _, [] => True
  | room, .char c :: ts =>
    if Terminal.Vt.Ref.width c = 0 then 0 < room ∧ Marked (room - 1) ts else Marked 8 ts
  | _, .text _ :: ts => Marked 8 ts
  | _, _ :: ts => Marked 0 ts

@[expose, reducible]
def Drawing (bytes : List UInt8) : Prop :=
  ∃ ts : List Terminal.Stream.Token,
    bytes = ts.flatMap Terminal.Stream.Token.bytes ∧
      (∀ t ∈ ts,
        t.Ok ∧
          ((∃ ss, t.reads = some ss ∧ ∀ s ∈ ss, Draws s) ∨
            ∃ c, t = .char c ∧ (t.verdict = .departs .text ∨ t.verdict = .widens))) ∧
      Marked 0 ts

@[expose, reducible]
def Confined {V : Type} (T : Terminal.Ops V) (Sel : Machine) : Prop :=
  ∀ (s : State) (snapshot : Snapshot) (statusOf : String → Display.Status.Status) (loaded : Bool)
    (paint : Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat) (v : V),
    Ready T v →
      Rest T
            (T.feed v
              (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge (T.colCount v)
                (T.rowCount v))) =
          Rest T v ∧
        Drawing
          (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge (T.colCount v)
            (T.rowCount v)) ∧
        ∀ before : List (List UInt8),
          Rest T
                (T.feed v
                  (Sel.update before
                    (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge
                      (T.colCount v) (T.rowCount v)))) =
              Rest T v ∧
            Drawing
              (Sel.update before
                (Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge (T.colCount v)
                  (T.rowCount v)))

@[expose, reducible]
def Paints (Sel : Machine) (S : Linger.Display.Statuses) (L : Linger.Display.Listings)
    (align : String → String → Option Fuzzy.Alignment)
    (rowAnsi : Terminal.Vt.Row → Terminal.Vt.Pen → List UInt8 × Terminal.Vt.Pen) : Prop :=
  (∀ (s : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
      (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
      (remoteAge : Option Nat) (cols rows : Nat),
      Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows =
        (List.range (max 1 rows)).map fun y =>
          Terminal.Vt.Ref.csi [0] 0x6D ++
            (rowAnsi
                (lineRow cols
                  ((lines S L Sel.row align s snapshot statusOf loaded paint savedTmux remoteAge
                        rows).getD
                    y []))
                {}).1) ∧
    (∀ (s : State) (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status)
      (loaded : Bool) (paint : Linger.Display.Listing.Paint) (savedTmux : Bool)
      (remoteAge : Option Nat) (cols rows : Nat),
      Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows =
        Terminal.Vt.Ref.csi [0] 0x6D ++ Terminal.Vt.Ref.csi [] 0x48 ++
          (((List.range (max 1 rows)).map fun y =>
                  (rowAnsi
                      (lineRow cols
                        ((lines S L Sel.row align s snapshot statusOf loaded paint savedTmux
                              remoteAge rows).getD
                          y []))
                      {}).1).intersperse
              [0x0D, 0x0A]).flatten) ∧
    (∀ before after : List (List UInt8),
      Sel.update before after =
        ((List.range after.length).map fun y =>
            if before[y]? = after[y]? then []
            else Terminal.Vt.Ref.csi [y + 1, 1] 0x48 ++ after[y]?.getD []).flatten) ∧
    ∀ (snapshot : Snapshot) (target : String), Sel.row snapshot target = rowOf snapshot target

@[expose, reducible]
def Shows.on {V : Type} (T : Terminal.Ops V) (Sel : Machine) (S : Linger.Display.Statuses)
    (L : Linger.Display.Listings) (align : String → String → Option Fuzzy.Alignment)
    (rowAnsi : Terminal.Vt.Row → Terminal.Vt.Pen → List UInt8 × Terminal.Vt.Pen) : Prop :=
  Shows Sel (Ready T) T.feed T.getRow T.colCount T.rowCount S L align ∧
    Confined T Sel ∧ Readies T Sel ∧ Paints Sel S L align rowAnsi

end Linger.Selector.Picker
