module

public import Linger.Display.CoreSpec
import Linger.App.CoreSpec
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status

/-! # What a status declares

A status is the classification the legend's predicates state, each of its glyphs and words says
one thing, a listing reads a saved, a remote and an unanswering row by them
(`App.StatusDeclared`), and `status_declared` takes the place of the headlines that stated each
column, each glyph and each row apart, which are derived here from it for any status that
declares what it shows. -/

namespace Linger.App

open Linger.Display

/-- **Linger's status is what its legend declares** (`status_declared`): its classifier computes
the legend's predicates, each glyph and porcelain word reads one status, the legend and the summary
list them, and a listing reads a saved, a remote and an unanswering row by them. -/
theorem status_declared_holds :
    StatusDeclared Status.classify Status.mark Status.icon Status.legend Status.summary
      Status.attentionName Status.ofAttentionName Status.name Status.ofName Listing.rowStatus := by
  refine
    ⟨Status.classify_iff, fun a b => ⟨Status.mark_injective a b, congrArg Status.mark⟩, fun x y =>
      ⟨Status.icon_injective x y, congrArg Status.icon⟩, Status.mark_ne_icon, rfl,
      Status.ofName_name, Status.ofAttentionName_attentionName, Status.legend_blocks,
      Status.summary_exact, fun status st => ⟨?_, ?_, fun h => ?_⟩,
      (Status.classify_iff _ _).mpr ⟨⟨rfl, rfl⟩, rfl⟩⟩
  · rw [Listing.rowStatus_ended]
    split <;> simp_all [Status.Is, Status.Attention.Is, Status.State.Is]
  · rw [Listing.rowStatus_remote_saved]
    obtain ⟨a, st⟩ := st
    refine
      ⟨{ daemonUp := false,
         exit := if st = .exitedOk then some 0 else if st = .exitedBad then some 1 else none,
         unseen := a == .unread, asks := a == .asked },
        rfl, rfl, ?_⟩
    cases a <;> cases st <;> simp [Status.Is, Status.Attention.Is, Status.State.Is]
  · rw [Listing.rowStatus_remote_saved]
    simp [h]

namespace StatusDeclared

variable {classify : Status.Obs → Status.Status} {mark : Status.Attention → Char}
  {icon : Status.State → Char} {legend : List String} {summary : List Status.Attention → String}
  {attentionName : Status.Attention → String} {ofAttentionName : String → Status.Attention}
  {name : Status.State → String} {ofName : String → Status.State}
  {rowStatus : Listing.Row → Status.Status}

/-- A status's attention is the one the legend's predicate states of what it observes. -/
theorem attention_iff
    (d :
      StatusDeclared classify mark icon legend summary attentionName ofAttentionName name ofName
        rowStatus)
    (o : Status.Obs) (a : Status.Attention) : (classify o).attention = a ↔ a.Is o := by
  constructor
  · rintro rfl
    exact ((d.1 o (classify o)).mp rfl).1
  · intro h
    exact
      congrArg Status.Status.attention
        ((d.1 o ⟨a, (classify o).state⟩).mpr ⟨h, ((d.1 o (classify o)).mp rfl).2⟩)

/-- A status's state is the one the legend's predicate states of what it observes. -/
theorem state_iff
    (d :
      StatusDeclared classify mark icon legend summary attentionName ofAttentionName name ofName
        rowStatus)
    (o : Status.Obs) (x : Status.State) : (classify o).state = x ↔ x.Is o := by
  constructor
  · rintro rfl
    exact ((d.1 o (classify o)).mp rfl).2
  · intro h
    exact
      congrArg Status.Status.state
        ((d.1 o ⟨(classify o).attention, x⟩).mpr ⟨((d.1 o (classify o)).mp rfl).1, h⟩)

/-- **`attention_independent`, which `status_declared` replaced**: two observations that agree on
the asks and the unseen lines get the same attention. -/
theorem attention_independent
    (d :
      StatusDeclared classify mark icon legend summary attentionName ofAttentionName name ofName
        rowStatus)
    (o o' : Status.Obs) (asks : o.asks = o'.asks) (unseen : o.unseen = o'.unseen) :
    (classify o).attention = (classify o').attention := by
  refine (d.attention_iff o _).mpr ?_
  have h := (d.attention_iff o' (classify o').attention).mp rfl
  generalize (classify o').attention = a at h ⊢
  cases a <;> simp_all [Status.Attention.Is]

/-- **`state_independent`, which `status_declared` replaced**: two observations that agree on what
the session's lifecycle reports get the same state. -/
theorem state_independent
    (d :
      StatusDeclared classify mark icon legend summary attentionName ofAttentionName name ofName
        rowStatus)
    (o o' : Status.Obs) (known : o.known = o'.known) (daemonUp : o.daemonUp = o'.daemonUp)
    (exit : o.exit = o'.exit) (progress : o.progress = o'.progress)
    (running : o.running = o'.running) : (classify o).state = (classify o').state := by
  refine (d.state_iff o _).mpr ?_
  have h := (d.state_iff o' (classify o').state).mp rfl
  generalize (classify o').state = x at h ⊢
  cases x <;> simp_all [Status.State.Is]

/-- **`icon_glyphs`, which `status_declared` replaced**: each attention has its own mark and each
state its own icon, no mark is an icon, no attention marks a blank, and the legend gives each
glyph one line, which begins with it, under its column's heading. -/
theorem icon_glyphs
    (d :
      StatusDeclared classify mark icon legend summary attentionName ofAttentionName name ofName
        rowStatus) :
    (∀ a b, mark a = mark b → a = b) ∧
      (∀ a b, icon a = icon b → a = b) ∧
      (∀ a s, mark a ≠ icon s) ∧
      mark .none = ' ' ∧
      ∃ marks states,
        legend = "Attention" :: marks ++ "State" :: states ∧
          (∀ a : Status.Attention,
            a ≠ .none → (marks.map fun line => line.toList.head?).count (some (mark a)) = 1) ∧
          (∀ line ∈ marks, ∃ a : Status.Attention, a ≠ .none ∧ line.toList.head? = some (mark a)) ∧
          (∀ s, (states.map fun line => line.toList.head?).count (some (icon s)) = 1) ∧
          ∀ line ∈ states, ∃ s, line.toList.head? = some (icon s) := by
  obtain ⟨-, markOne, iconOne, apart, blank, -, -, legendOk, -⟩ := d
  exact ⟨fun a b => (markOne a b).mp, fun a b => (iconOne a b).mp, apart, blank, legendOk⟩

/-- **A host that does not answer reads `?` with no attention**, as `fault_contained` says of a
remote host, of any status that declares what it shows. -/
theorem unanswered
    (d :
      StatusDeclared classify mark icon legend summary attentionName ofAttentionName name ofName
        rowStatus) :
    classify { known := false } = ⟨.none, .unknown⟩ := (d.1 _ _).mpr ⟨⟨rfl, rfl⟩, rfl⟩

end StatusDeclared

end Linger.App
