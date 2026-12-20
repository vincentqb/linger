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
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.State

public section

/-! # A frame keeps the rest of the terminal it draws on and only draws

A frame is a repaint of its picture (`gridAnsi`), and an update moves the cursor to each row that
differs and paints it from the default pen. Each piece they write, a reset, a pen's SGR, a
character, CR and LF and CUP, leaves the fields of the rest as it found them, and so does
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

private theorem keepsRest_sgr0 : KeepsRest (csiNum 0 0x6D) :=
  fixes_csiNum psBlind_vtRest 0 0x6D (by decide) (by decide) vtRest_sgr

private theorem keepsRest_cup (a b : Nat) : KeepsRest (csiNum2 a b 0x48) :=
  fixes_csiNum2 psBlind_vtRest a b 0x48 (by decide) (by decide) vtRest_cup

private theorem keepsRest_cha (n : Nat) : KeepsRest (csiNum n 0x47) :=
  fixes_csiNum psBlind_vtRest n 0x47 (by decide) (by decide) vtRest_cha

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
  (Fixes.streamPred vtRest).rowAnsi keepsRest_penSgr keepsRest_utf8_safe keepsRest_utf8s row p

private theorem keepsRest_rowPaint (row : Row) (p : Pen) : KeepsRest (rowPaint row p).1 :=
  (Fixes.streamPred vtRest).rowPaint keepsRest_penSgr keepsRest_utf8_safe keepsRest_utf8s
    keepsRest_cha row p

private theorem keepsRest_gridAnsi (g : Array Row) : KeepsRest (gridAnsi g) :=
  (Fixes.streamPred vtRest).gridAnsi keepsRest_sgr0 keepsRest_home keepsRest_crlf keepsRest_rowPaint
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
    have := (good_of_liveReachable hv.1.1).rowsLe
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

/-! ## The takeover readies a terminal -/

/-- What the chooser writes as it takes a terminal, from a state between control sequences and
characters, ends between them, with mouse and focus reports and the keypad's application mode off,
the cursor hidden and bracketed paste on, and its insert mode and autowrap as they were. -/
private theorem mmap_enterAnsi :
    ∃ f : Modes → Modes, MMap f enterAnsi ∧ ∀ m, (f m).insert = m.insert ∧ (f m).wrap = m.wrap := by
  have alt : MMap id (modeSet 1049 true) :=
    (mmap_modeSet 1049 true (by decide) (by decide) (by decide)).congr fun m => by
      show (Vt.enterAlt { Vt.init 1 1 with modes := m }).modes = m
      rw [modes_enterAlt]
  have keypad : MMap (fun m => { m with appKeypad := false }) (escSeq 0x3E) := mmap_keypad false
  have reset : MMap id Terminal.Keys.reset.bytes :=
    mmap_id_marked (by decide) (by decide) [4] (by decide) (by decide)
  have pop : MMap id Terminal.Keys.pop.bytes :=
    mmap_id_marked (by decide) (by decide) [99] (by decide) (by decide)
  exact
    ⟨_,
      (((((((((((((((mmap_mouseAnsi 0).comp (mmap_encodingAnsi .none)).comp (mmap_focus false)).comp
                                                        keypad).comp
                                                    reset).comp
                                                pop).comp
                                            alt).comp
                                        pop).comp
                                    mmap_id_margins).comp
                                mmap_id_unlink).comp
                            mmap_id_stbm).comp
                        (mmap_id_charset 0x28 0x42 (by decide) (by decide) (by decide))).comp
                    (mmap_id_charset 0x29 0x42 (by decide) (by decide) (by decide))).comp
                mmap_id_si).comp
            (mmap_cursorVis false)).comp
        (mmap_bracketed true),
      fun _ => ⟨rfl, rfl⟩⟩

/-- DECSTBM from the first row to the last, on a screen of two rows or more, makes the whole
screen the scroll region. -/
private theorem stStbm_whole (s : Sticky) (h : 2 ≤ s.rows) :
    (stStbm 0 (s.rows - 1) s).top = 0 ∧ (stStbm 0 (s.rows - 1) s).bot = s.rows - 1 := by
  have h1 : 0 < s.rows - 1 := by omega
  have h2 : s.rows - 1 < s.rows := by omega
  rw [stStbm_of h1 h2]
  exact ⟨rfl, rfl⟩

/-- What the chooser writes as it takes a terminal, from a state between control sequences and
characters, switches it to the alternate screen, leaves its sticky fields as they were as it turns
the left and right margins off and ends a hyperlink, makes the whole screen the scroll region, and
designates ASCII in G0 and G1 and shifts G0 in: its input quiet and kitty's keyboard flags popped
on the alternate screen write no sticky field. -/
private theorem smap_enterAnsi :
    SMap
      (fun s =>
        { stStbm 0 ((stAlt true s).rows - 1) (stAlt true s) with
          g0 := false, g1 := false, so := false })
      enterAnsi :=
  have safe :
    ∀ n on,
      (n = 9 ∨
          n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003 ∨ n = 1005 ∨ n = 1006 ∨ n = 1015 ∨ n = 1016) →
        SMap id (modeSet n on) :=
    fun n on h =>
    smap_id_modeSet_safe n on (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have quiet :
    SMap id
      (Terminal.Render.mouseAnsi 0 ++ Terminal.Render.encodingAnsi .none ++ modeSet 1004 false ++
        escSeq 0x3E ++
        Terminal.Keys.reset.bytes ++
        Terminal.Keys.pop.bytes) :=
    SMap.append
      (SMap.append
        (SMap.append
          (SMap.append
            (SMap.append
              (SMap.streamPred.mouseAnsi 0 (fun n on h => safe n on (by omega)) fun h =>
                absurd h (by decide))
              (SMap.streamPred.encodingAnsi .none fun n on h => safe n on (by omega)))
            (smap_id_modeSet_safe 1004 false (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)))
          (smap_id_escSeq 0x3E (by decide)))
        (smap_id_marked (by decide) (by decide) [4] (by decide) (by decide)))
      (smap_id_marked (by decide) (by decide) [99] (by decide) (by decide))
  ((((((((((quiet.comp (smap_modeSet 1049 true (by decide) (by decide))).comp
                                        (smap_id_marked (by decide) (by decide) [99] (by decide)
                                          (by decide))).comp
                                    (smap_id_modeSet_safe 69 false (by decide) (by decide)
                                      (by decide) (by decide) (by decide) (by decide))).comp
                                smap_id_unlink).comp
                            smap_stbm_plain).comp
                        (smap_charset 0x28 0x42 (by decide) (by decide) (by decide))).comp
                    (smap_charset 0x29 0x42 (by decide) (by decide) (by decide))).comp
                smap_si).comp
            (smap_id_modeSet_safe 25 false (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide))).comp
        (smap_id_modeSet_safe 2004 true (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide))).congr
    fun _ => by simp [stCharset, stSetMode]

/-- An ESC leaves the modes of any terminal as they were: it abandons a sequence, holds the ESC of
a string's possible ST, or begins a sequence, and a character it ends prints U+FFFD. -/
private theorem modes_step_esc (v : Vt) : (v.step 0x1B).modes = v.modes := by
  cases h : v.pstate with
  | ground =>
    rw [step_of_ground 0x1B h]
    exact modes_abortUtf8 v 0x1B
  | esc =>
    rw [step_of_esc 0x1B h]
    exact modes_abortUtf8 v 0x1B
  | escInter i =>
    rw [step_of_escInter 0x1B h]
    exact modes_abortUtf8 v 0x1B
  | csi s =>
    rw [step_of_csi 0x1B h]
    exact modes_abortUtf8 v 0x1B
  | osc acc e =>
    rw [step_of_osc 0x1B h]
    cases e <;> exact modes_abortUtf8 v 0x1B
  | str sos e =>
    rw [step_of_str 0x1B h]
    cases e <;> exact modes_abortUtf8 v 0x1B
  | c1
    p =>
    have hw : (v.resume 0x1B).pstate = .ground := by
      unfold Vt.resume
      rw [h]
      rfl
    have hs :
      v.step 0x1B =
        Vt.settle (((v.resume 0x1B).abortUtf8 0x1B).prints 0x1B)
          (((v.resume 0x1B).abortUtf8 0x1B).stepGround 0x1B) := by
      unfold Vt.step
      dsimp only
      rw [ps_abortUtf8, hw]
    rw [hs]
    have hr : (v.resume 0x1B).modes = v.modes := by
      unfold Vt.resume
      rw [h]
    exact (modes_abortUtf8 (v.resume 0x1B) 0x1B).trans hr

/-- From any terminal, the `[` after an ESC opens a fresh collector and changes nothing else: an
ESC at a boundary or in a sequence begins one, and in an OSC or a string the `[` after its ESC
abandons it. -/
private theorem esc_open_csi_eq (v : Vt) :
    (v.step 0x1B).step 0x5B = { v.step 0x1B with pstate := .csi {} } := by
  obtain ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩⟩ := Terminal.Vt.Conform.step_esc_any v
  · rw [step_of_esc_quiet 0x5B he hz]
    rfl
  · rw [step_of_osc_quiet 0x5B he hz, Terminal.Vt.Conform.stepOsc_esc _ _ (x := 0x5B) (by decide)]
    rfl
  · rw [step_of_str 0x5B he, abortUtf8_of_uz 0x5B hz,
      Terminal.Vt.Conform.stepStr_esc _ _ (x := 0x5B) (by decide)]
    rfl

/-- From a live terminal in any parser state, `ESC [` and what follows it read as from the
terminal its ESC leaves, quiesced: the ESC abandons any sequence or string the terminal was in. -/
private theorem feed_esc_csi {v : Vt} (hv : LiveReachableVt v) (rest : List UInt8) :
    v.feed (0x1B :: 0x5B :: rest) = (v.step 0x1B).quiesce.feed (0x1B :: 0x5B :: rest) := by
  have hz := (Terminal.Vt.Conform.step_esc_any v).1
  have ha : (v.step 0x1B).u8acc = 0 :=
    u8Ok_of_liveReachable (v := v.step 0x1B) (Terminal.Vt.Live.feed hv [0x1B]) hz
  have hq : ((v.step 0x1B).quiesce.step 0x1B).step 0x5B = (v.step 0x1B).step 0x5B := by
    rw [esc_open_csi_eq v, esc_open_csi_eq (v.step 0x1B).quiesce,
      esc_step_eq (v := (v.step 0x1B).quiesce) rfl rfl]
    suffices
      ∀ w : Vt,
        w.u8need = 0 →
          w.u8acc = 0 →
          ({ { w.quiesce with pstate := .esc } with pstate := .csi {} } : Vt) =
            { w with pstate := .csi {} }
      from this (v.step 0x1B) hz ha
    intro w h0 h1
    cases w
    subst h0
    subst h1
    rfl
  simp only [feed_cons, hq]

/-- **Taking a terminal readies it.** What linger's chooser writes as it takes a terminal leaves
any terminal it takes, in whatever parser state, scroll region and character sets a program left,
one it draws on: between control sequences and characters, its insert mode and autowrap as
`Taken` gives them, the whole screen as its scroll region and ASCII in G0 and G1. Its first ESC
abandons any sequence or string the program left open, so it reads as from that terminal at a
boundary. -/
theorem readies_holds : Readies Terminal.ops Linger.Selector.impl := by
  intro v ⟨live, hins, hwrap⟩
  have hv : LiveReachableVt v := live
  have hw : LiveReachableVt (v.step 0x1B).quiesce :=
    Terminal.Vt.Live.quiesce (Terminal.Vt.Live.feed hv [0x1B])
  have hfeed : v.feed enterAnsi = (v.step 0x1B).quiesce.feed enterAnsi := by
    rw [show enterAnsi = 0x1B :: 0x5B :: enterAnsi.drop 2 by decide +kernel]
    exact feed_esc_csi hv _
  obtain ⟨f, hmap, hf⟩ := mmap_enterAnsi
  obtain ⟨hg', hu', hm⟩ := hmap (v.step 0x1B).quiesce rfl rfl
  have hs :
    stick ((v.step 0x1B).quiesce.feed enterAnsi) =
      {
        stStbm 0 ((stAlt true (stick (v.step 0x1B).quiesce)).rows - 1)
          (stAlt true (stick (v.step 0x1B).quiesce)) with
        g0 := false, g1 := false, so := false } :=
    (smap_enterAnsi (v.step 0x1B).quiesce rfl).2
  have hmodes : (v.step 0x1B).quiesce.modes = v.modes := modes_step_esc v
  have hgood := good_of_liveReachable (Terminal.Vt.Live.feed hw enterAnsi)
  have hR :
    ((v.step 0x1B).quiesce.feed enterAnsi).rows =
      (stAlt true (stick (v.step 0x1B).quiesce)).rows := by
    show (stick ((v.step 0x1B).quiesce.feed enterAnsi)).rows = _
    rw [hs]
    show (stStbm 0 _ (stAlt true (stick (v.step 0x1B).quiesce))).rows = _
    unfold stStbm
    split <;> rfl
  have hreg :
    (stick ((v.step 0x1B).quiesce.feed enterAnsi)).top = 0 ∧
      (stick ((v.step 0x1B).quiesce.feed enterAnsi)).bot =
        ((v.step 0x1B).quiesce.feed enterAnsi).rows - 1 := by
    have ht := hgood.topLe
    have hb := hgood.botLt
    have hpos := hgood.rowsPos
    by_cases h1 : ((v.step 0x1B).quiesce.feed enterAnsi).rows = 1
    · rw [h1] at hb ⊢
      show
        ((v.step 0x1B).quiesce.feed enterAnsi).top = 0 ∧
          ((v.step 0x1B).quiesce.feed enterAnsi).bot = 1 - 1
      omega
    · rw [hR] at h1 hpos ⊢
      rw [hs]
      exact stStbm_whole (stAlt true (stick (v.step 0x1B).quiesce)) (by omega)
  show Ready Terminal.ops (v.feed enterAnsi)
  rw [hfeed]
  refine
    ⟨⟨Terminal.Vt.Live.feed hw enterAnsi, ?_, ?_⟩, (atBoundary_iff _).mpr ⟨hg', hu'⟩, hreg.1,
      hreg.2, ?_, ?_⟩
  · show ((v.step 0x1B).quiesce.feed enterAnsi).modes.insert = false
    rw [hm, (hf _).1, hmodes]
    exact hins
  · show ((v.step 0x1B).quiesce.feed enterAnsi).modes.wrap = true
    rw [hm, (hf _).2, hmodes]
    exact hwrap
  · show (stick ((v.step 0x1B).quiesce.feed enterAnsi)).g0 = false
    rw [hs]
  · show (stick ((v.step 0x1B).quiesce.feed enterAnsi)).g1 = false
    rw [hs]

end Linger.Selector.Picker
