module

public import Linger.Selector.CoreSpec.Ops
public import Linger.Selector.CoreCode.Picker
public import Terminal.CoreCode.Ops
import all Linger.Selector.CoreCode.Picker
-- The repaint's rungs, the emulator's fields and what keeps them are module-private, hence
-- `import all`.
import all Linger.Selector.Proofs.Repaint
import Linger.Selector.Proofs.Draws
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.State

public section

/-! # A frame keeps the rest of the terminal it draws on and only draws

A frame is a repaint of its picture (`gridAnsi`), and an update moves the cursor to each row that
differs and paints it from the default pen. Each piece they write, a reset, a pen's SGR, a
character, CR and LF, CUP and CHA, leaves the fields of the rest as it found them, and so does
every stream of those pieces (`Fixes`, of `Terminal.Proofs.Render.Keeps`). Over a terminal between
control sequences and characters, the rest is those fields, so the chooser's frames and updates
keep it; and those pieces are tokens that only draw (`Linger.Selector.Proofs.Draws`), so the
frames and updates only draw (`Confined`). -/

namespace Linger.Selector.Picker

open Terminal.Vt Terminal.Render

/-- The fields of the rest among those printing leaves (`offScreen`). -/
private def offRest (o : OffScreen) :
    Nat × Nat × Modes × Nat × Nat × String × Bool × Bool × Bool × Option (Array Row × Saved) :=
  (o.cols, o.rows, o.modes, o.top, o.bot, o.title, o.g0, o.g1, o.so, o.alt)

/-- The fields of a terminal's rest. -/
private def vtRest (w : Vt) := offRest (offScreen w)

private theorem psBlind_vtRest : PsBlind vtRest := fun _ _ _ => rfl

private theorem vtRest_print (w : Vt) (c : Char) : vtRest (w.print c) = vtRest w := by
  unfold vtRest; rw [off_print]

private theorem vtRest_sgr (w : Vt) (t : CsiState) : vtRest (w.csiDispatch t 0x6D) = vtRest w := by
  rw [frame_csiDispatch_sgr]; rfl

private theorem vtRest_cup (w : Vt) (t : CsiState) : vtRest (w.csiDispatch t 0x48) = vtRest w := by
  rw [frame_csiDispatch_cup]; rfl

private theorem vtRest_cha (w : Vt) (t : CsiState) : vtRest (w.csiDispatch t 0x47) = vtRest w := by
  rw [frame_csiDispatch_cha]; rfl

/-- Bytes that keep the fields of the rest, from a state between control sequences and
characters to another. -/
private abbrev KeepsRest (bs : Bytes) : Prop := Fixes vtRest bs

private theorem keepsRest_penSgr (p : Pen) : KeepsRest (penSgr p) :=
  fixes_penSgr psBlind_vtRest p vtRest_sgr

private theorem keepsRest_cha (n : Nat) : KeepsRest (csiNum n 0x47) :=
  fixes_csiNum psBlind_vtRest n 0x47 (by decide) (by decide) vtRest_cha

private theorem keepsRest_sgr0 : KeepsRest (csiNum 0 0x6D) :=
  fixes_csiNum psBlind_vtRest 0 0x6D (by decide) (by decide) vtRest_sgr

private theorem keepsRest_cup (a b : Nat) : KeepsRest (csiNum2 a b 0x48) :=
  fixes_csiNum2 psBlind_vtRest a b 0x48 (by decide) (by decide) vtRest_cup

private theorem keepsRest_utf8_safe (ch : Char) : KeepsRest (utf8 (safeChar ch)) := by
  intro w hg hu
  obtain ⟨hg', hu'⟩ := utf8_feed_ground_need (safeChar ch) (safeChar_printable ch) hg hu
  exact
    ⟨hg', hu',
      proj_glyph_run vtRest_print (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ hg fun b hb =>
        (utf8_no_ctl _ (safeChar_ge ch).1 (safeChar_ge ch).2 b hb).1⟩

private theorem keepsRest_utf8s (cs : List Char) : KeepsRest (utf8s cs) := by
  intro w hg hu
  obtain ⟨hg', hu'⟩ := utf8s_feed_ground_need cs hg hu
  exact
    ⟨hg', hu',
      proj_glyph_run vtRest_print (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ hg fun b hb =>
        (utf8s_no_ctl cs b hb).1⟩

private theorem keepsRest_crlf : KeepsRest [0x0D, 0x0A] := by
  intro w hg hu
  rw [crlf_feed hg hu]
  refine
    ⟨by
      rw [ps_lineFeed]; exact hg, by
      rw [un_lineFeed]; exact hu, ?_⟩
  rw [frame_lineFeed]; rfl

private theorem keepsRest_home : KeepsRest (csiB ++ [0x48]) := by
  have h := fixes_csi_seq psBlind_vtRest [] 0x48 ParamBytes.nil (by decide) (by decide) vtRest_cup
  rwa [List.append_nil] at h

private theorem keepsRest_rowAnsi (row : Row) (p : Pen) : KeepsRest (rowAnsi row p).1 :=
  (Fixes.streamPred vtRest).rowAnsi keepsRest_penSgr keepsRest_utf8_safe keepsRest_utf8s
    keepsRest_cha row p

private theorem keepsRest_gridAnsi (g : Array Row) : KeepsRest (gridAnsi g) :=
  (Fixes.streamPred vtRest).gridAnsi keepsRest_sgr0 keepsRest_home keepsRest_crlf keepsRest_rowAnsi
    g

private theorem keepsRest_updateFrom :
    ∀ (y : Nat) (before after : List (List UInt8)),
      (∀ r ∈ after, KeepsRest r) → KeepsRest (updateFrom y before after)
  | _, _, [], _ => by
    rw [updateFrom]; exact Fixes.nil vtRest
  | y, before, row :: after, h => by
    rw [updateFrom]
    refine
      Fixes.append ?_
        (keepsRest_updateFrom (y + 1) before.tail after fun r hr => h r (List.mem_cons_of_mem _ hr))
    split
    · exact Fixes.nil vtRest
    · exact Fixes.append (keepsRest_cup (y + 1) 1) (h row List.mem_cons_self)

private theorem keepsRest_frameRows (s : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ∀ r ∈ frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      KeepsRest r := by
  intro r hr
  unfold frameRows at hr
  obtain ⟨row, -, rfl⟩ := List.mem_map.mp hr
  exact Fixes.append keepsRest_sgr0 (keepsRest_rowAnsi row {})

/-- Bytes that keep the fields of the rest keep the rest of a terminal between control sequences
and characters, as the toolkit's operations show it. -/
private theorem rest_of_keepsRest (v : Vt) (hb : v.atBoundary = true) (bs : Bytes)
    (h : KeepsRest bs) : Rest Terminal.ops (Terminal.ops.feed v bs) = Rest Terminal.ops v := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).mp hb
  obtain ⟨hg', hu', hπ⟩ := h v hg hu
  simp only [vtRest, offRest, offScreen, Prod.mk.injEq] at hπ
  obtain ⟨hc, hr, hm, ht, hbot, hti, h0, h1, hso, halt⟩ := hπ
  have hst : stick (v.feed bs) = stick v := by
    unfold stick; rw [hr, ht, hbot, h0, h1, hso, halt]
  have hbd : (v.feed bs).atBoundary = v.atBoundary := by rw [(atBoundary_iff _).mpr ⟨hg', hu'⟩, hb]
  show
    ((v.feed bs).colCount, (v.feed bs).rowCount, (v.feed bs).getModes, stick (v.feed bs),
        (v.feed bs).windowTitle, (v.feed bs).atBoundary) =
      (v.colCount, v.rowCount, v.getModes, stick v, v.windowTitle, v.atBoundary)
  rw [hst, hbd]
  simp only [Vt.colCount, Vt.rowCount, Vt.getModes, Vt.windowTitle]
  rw [hc, hr, hm, hti]

/-- **Each frame keeps the rest of the terminal it draws on and only draws.** Written over a
terminal the chooser draws on, linger's frame of any state leaves the terminal's size, modes,
`Sticky` fields, window title and boundary as they were and writes only what draws, and so does
its update from any rows to that frame's rows. -/
theorem confined_holds : Confined Terminal.ops Linger.Selector.impl := by
  intro s snapshot statusOf loaded paint savedTmux remoteAge v hv
  have hrows : v.rowCount ≤ 65534 := by
    have := (good_of_liveReachable hv.1).rowsLe
    show v.rows ≤ 65534
    omega
  refine
    ⟨rest_of_keepsRest v hv.2.1 _ ?_,
      frame_drawing s snapshot statusOf loaded paint savedTmux remoteAge v.colCount v.rowCount,
      fun before =>
      ⟨rest_of_keepsRest v hv.2.1 _ ?_,
        update_drawing s snapshot statusOf loaded paint savedTmux remoteAge v.colCount v.rowCount
          before hrows⟩⟩
  · show
      KeepsRest (frame s snapshot statusOf loaded paint savedTmux remoteAge v.colCount v.rowCount)
    rw [frame_eq]; exact keepsRest_gridAnsi _
  · show
      KeepsRest
        (update before
          (frameRows s snapshot statusOf loaded paint savedTmux remoteAge v.colCount v.rowCount))
    exact keepsRest_updateFrom 0 before _ (keepsRest_frameRows _ _ _ _ _ _ _ _ _)

end Linger.Selector.Picker
