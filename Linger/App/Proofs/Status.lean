module

import Linger.App.CoreSpec
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status

namespace Linger.App

open Linger.Display

theorem status_declared_holds : StatusDeclared status listing := by
  simp only [StatusDeclared, status_classify, status_mark, status_icon, status_legend,
    status_summary, status_attentionName, status_ofAttentionName, status_name, status_ofName,
    listing_rowStatus]
  refine
    ⟨Status.classify_iff, fun a b => ⟨Status.mark_injective a b, congrArg Status.mark⟩, fun x y =>
      ⟨Status.icon_injective x y, congrArg Status.icon⟩, Status.icon_conventional,
      Status.mark_ne_icon, rfl, Status.ofName_name, Status.ofAttentionName_attentionName,
      Status.legend_listed, Status.summary_exact, fun status st => ⟨?_, ?_, ?_, fun h => ?_⟩,
      (Status.classify_iff _ _).mpr ⟨⟨rfl, rfl⟩, rfl⟩⟩
  · rw [Listing.rowStatus_ended]
    split <;> simp_all [Status.Is, Status.Attention.Is, Status.State.Is]
  · rw [Listing.rowStatus_recorded]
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

variable {S : Statuses} {L : Listings}

theorem attention_iff (d : StatusDeclared S L) (o : Status.Obs) (a : Status.Attention) :
    (S.classify o).attention = a ↔ a.Is o := by
  constructor
  · rintro rfl
    exact ((d.1 o (S.classify o)).mp rfl).1
  · intro h
    exact
      congrArg Status.Status.attention
        ((d.1 o ⟨a, (S.classify o).state⟩).mpr ⟨h, ((d.1 o (S.classify o)).mp rfl).2⟩)

theorem state_iff (d : StatusDeclared S L) (o : Status.Obs) (x : Status.State) :
    (S.classify o).state = x ↔ x.Is o := by
  constructor
  · rintro rfl
    exact ((d.1 o (S.classify o)).mp rfl).2
  · intro h
    exact
      congrArg Status.Status.state
        ((d.1 o ⟨(S.classify o).attention, x⟩).mpr ⟨((d.1 o (S.classify o)).mp rfl).1, h⟩)

theorem attention_independent (d : StatusDeclared S L) (o o' : Status.Obs) (asks : o.asks = o'.asks)
    (unseen : o.unseen = o'.unseen) : (S.classify o).attention = (S.classify o').attention := by
  refine (d.attention_iff o _).mpr ?_
  have h := (d.attention_iff o' (S.classify o').attention).mp rfl
  generalize (S.classify o').attention = a at h ⊢
  cases a <;> simp_all [Status.Attention.Is]

theorem state_independent (d : StatusDeclared S L) (o o' : Status.Obs) (known : o.known = o'.known)
    (daemonUp : o.daemonUp = o'.daemonUp) (exit : o.exit = o'.exit)
    (progress : o.progress = o'.progress) (running : o.running = o'.running) :
    (S.classify o).state = (S.classify o').state := by
  refine (d.state_iff o _).mpr ?_
  have h := (d.state_iff o' (S.classify o').state).mp rfl
  generalize (S.classify o').state = x at h ⊢
  cases x <;> simp_all [Status.State.Is]

theorem legend_blocks (d : StatusDeclared S L) :
    ∃ marks states,
      S.legend = "Attention" :: marks ++ "State" :: states ∧
        (∀ a : Status.Attention,
          a ≠ .none → marks.count (Status.legendLine (S.mark a) a.meaning) = 1) ∧
        (∀ line ∈ marks,
          ∃ a : Status.Attention, a ≠ .none ∧ line = Status.legendLine (S.mark a) a.meaning) ∧
        (∀ s, states.count (Status.legendLine (S.icon s) s.meaning) = 1) ∧
        ∀ line ∈ states, ∃ s, line = Status.legendLine (S.icon s) s.meaning := by
  obtain ⟨-, markOne, iconOne, -, -, -, -, -, legend, -⟩ := d
  refine ⟨_, _, legend, fun a ha => ?_, fun line told => ?_, fun s => ?_, fun line told => ?_⟩
  · have apart :
      ([Status.Attention.asked, .unread].map fun a =>
          Status.legendLine (S.mark a) a.meaning).Nodup :=
      List.Pairwise.map _
        (fun a b (ne : a ≠ b) same => ne ((markOne a b).mp (Status.legendLine_glyph same)))
        (by decide)
    rw [apart.count, ite_eq_left (List.mem_map_of_mem (by cases a <;> simp_all))]
  · obtain ⟨a, listed, rfl⟩ := List.mem_map.mp told
    exact
      ⟨a, by
        rintro rfl
        simp at listed, rfl⟩
  · have apart : (Status.State.listed.map fun x => Status.legendLine (S.icon x) x.meaning).Nodup :=
      List.Pairwise.map _
        (fun x y (ne : x ≠ y) same => ne ((iconOne x y).mp (Status.legendLine_glyph same)))
        Status.State.listed_nodup
    rw [apart.count, ite_eq_left (List.mem_map_of_mem (Status.State.mem_listed s))]
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp told
    exact ⟨x, rfl⟩

theorem icon_glyphs (d : StatusDeclared S L) :
    (∀ a b, S.mark a = S.mark b → a = b) ∧
      (∀ a b, S.icon a = S.icon b → a = b) ∧
      (∀ x c, (x, c) ∈ Status.State.conventional → S.icon x = c) ∧
      (∀ a s, S.mark a ≠ S.icon s) ∧
      S.mark .none = ' ' ∧
      ∃ marks states,
        S.legend = "Attention" :: marks ++ "State" :: states ∧
          (∀ a : Status.Attention,
            a ≠ .none → marks.count (Status.legendLine (S.mark a) a.meaning) = 1) ∧
          (∀ line ∈ marks,
            ∃ a : Status.Attention, a ≠ .none ∧ line = Status.legendLine (S.mark a) a.meaning) ∧
          (∀ s, states.count (Status.legendLine (S.icon s) s.meaning) = 1) ∧
          ∀ line ∈ states, ∃ s, line = Status.legendLine (S.icon s) s.meaning := by
  have blocks := d.legend_blocks
  obtain ⟨-, markOne, iconOne, conventional, apart, blank, -⟩ := d
  exact
    ⟨fun a b => (markOne a b).mp, fun a b => (iconOne a b).mp, conventional, apart, blank, blocks⟩

theorem unanswered (d : StatusDeclared S L) :
    S.classify { known := false } = ⟨.none, .unknown⟩ := (d.1 _ _).mpr ⟨⟨rfl, rfl⟩, rfl⟩

end StatusDeclared

end Linger.App
