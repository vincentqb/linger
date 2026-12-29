module

import all Terminal.CoreCode.Vt
import all Linger.Session.Proofs.Checkpoint
import all Terminal.Proofs.Render
import all Terminal.Proofs.Render.Shows

namespace Linger.Session

open Terminal
open Linger.Session.Checkpoint (Ckpt load save)

theorem resume_quiesced_any (c : Ckpt Vt.Vt) (w : Vt.Vt) (hgood : Vt.Good c.vt)
    (hren : Vt.Renderable c.vt) (htabs : Vt.TabsOk c.vt) (hh : Vt.HistoryLaid c.vt) :
    ∃ c',
      load (save c) = some c' ∧
        ((w.feed (Render.restore c'.vt)).pstate = .ground) ∧
        ((w.feed (Render.restore c'.vt)).u8need = 0) :=
  ⟨{ c with vt := c.vt.quiesce }, Checkpoint.load_save c hgood hren htabs hh,
    (Render.restore_quiesced_any _ w).1, (Render.restore_quiesced_any _ w).2⟩

theorem resume_cursor_any (c : Ckpt Vt.Vt) (w : Vt.Vt) (h : c.vt.pstate = .ground)
    (h8 : c.vt.u8need = 0) (ha : c.vt.u8acc = 0) (hgood : Vt.Good c.vt) (hren : Vt.Renderable c.vt)
    (htabs : Vt.TabsOk c.vt) (hh : Vt.HistoryLaid c.vt) (hgw : Vt.Good w) (hrw : Vt.Renderable w)
    (hua : w.u8acc = 0) (hun : w.u8need = 0) (hcols : w.cols = c.vt.cols)
    (hrows : w.rows = c.vt.rows) (ho : c.vt.modes.origin = false) :
    load (save c) = some c ∧
      ((w.feed (Render.restore c.vt)).cursor.x = c.vt.cursor.x) ∧
      ((w.feed (Render.restore c.vt)).cursor.y = c.vt.cursor.y) :=
  have hc :=
    Render.restore_cursor_any c.vt w hgood hgw hcols hrows ho hrw hua
      (Render.restore_placed_grid_any c.vt w hgw hrw hcols hrows hua hun hren)
  ⟨Checkpoint.load_save_exact c hgood hren htabs hh h h8 ha, hc.1, hc.2⟩

theorem resume_grid (c : Ckpt Vt.Vt) (h : c.vt.pstate = .ground) (h8 : c.vt.u8need = 0)
    (ha : c.vt.u8acc = 0) (hgood : Vt.Good c.vt) (hren : Vt.Renderable c.vt)
    (htabs : Vt.TabsOk c.vt) (hh : Vt.HistoryLaid c.vt) :
    load (save c) = some c ∧
      ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).grid = c.vt.grid := by
  refine ⟨Checkpoint.load_save_exact c hgood hren htabs hh h h8 ha, ?_⟩
  exact
    Render.restore_grid_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
      (Vt.renderable_init _ _) (Render.init_dims _ hgood).1 (Render.init_dims _ hgood).2 rfl rfl
      hgood hren

example :
    ∃ c : Ckpt Vt.Vt,
      c.vt.pstate = .ground ∧
        c.vt.u8need = 0 ∧
        c.vt.u8acc = 0 ∧ Vt.Good c.vt ∧ Vt.Renderable c.vt ∧ Vt.TabsOk c.vt ∧ Vt.HistoryLaid c.vt :=
  ⟨{ vt := Vt.Vt.init 80 24, cwd := "", fields := [] }, rfl, rfl, rfl, Vt.good_init 80 24,
    Vt.renderable_init 80 24, Vt.tabsOk_init 80 24, Vt.historyLaid_of_liveReachable (.init 80 24)⟩

theorem resume_tabs (c : Ckpt Vt.Vt) (h : c.vt.pstate = .ground) (h8 : c.vt.u8need = 0)
    (ha : c.vt.u8acc = 0) (hgood : Vt.Good c.vt) (hren : Vt.Renderable c.vt)
    (hvtabs : c.vt.tabs.size = c.vt.cols) (hh : Vt.HistoryLaid c.vt) :
    load (save c) = some c ∧
      ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).tabs = c.vt.tabs := by
  refine ⟨Checkpoint.load_save_exact c hgood hren hvtabs hh h h8 ha, ?_⟩
  exact
    Render.restore_tabs_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
      (Render.init_dims _ hgood).1 hvtabs

example :
    ((Vt.Vt.init 80 1).feed (Render.restore (Vt.Vt.init 80 1))).grid = (Vt.Vt.init 80 1).grid :=
  (resume_grid { vt := Vt.Vt.init 80 1, cwd := "", fields := [] } rfl rfl rfl (Vt.good_init 80 1)
      (Vt.renderable_init 80 1) (Vt.tabsOk_init 80 1)
      (Vt.historyLaid_of_liveReachable (.init 80 1))).2

theorem resume_sb (c : Ckpt Vt.Vt) (h : c.vt.pstate = .ground) (h8 : c.vt.u8need = 0)
    (ha : c.vt.u8acc = 0) (hgood : Vt.Good c.vt) (hren : Vt.Renderable c.vt)
    (htabs : Vt.TabsOk c.vt) (hh : Vt.HistoryLaid c.vt)
    (hne : (Render.sbRows c.vt).isEmpty = false) :
    load (save c) = some c ∧
      ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).sb.toList =
        (Render.sbRows c.vt).toList := by
  refine ⟨Checkpoint.load_save_exact c hgood hren htabs hh h h8 ha, ?_⟩
  exact
    Render.restore_sb_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
      (Vt.renderable_init _ _) hgood hren (Render.init_dims _ hgood).1 (Render.init_dims _ hgood).2
      rfl rfl hne

theorem resume_grid_of_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).grid = c.vt.grid :=
  Render.restore_grid_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
    (Vt.renderable_init _ _) (Render.init_dims _ (Checkpoint.load_good h)).1
    (Render.init_dims _ (Checkpoint.load_good h)).2 rfl rfl (Checkpoint.load_good h)
    (Checkpoint.load_renderable h)

theorem resume_tabs_of_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).tabs = c.vt.tabs :=
  Render.restore_tabs_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
    (Render.init_dims _ (Checkpoint.load_good h)).1 (Checkpoint.load_tabsOk h)

theorem resume_sb_of_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c)
    (hne : (Render.sbRows c.vt).isEmpty = false) :
    ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).sb.toList =
      (Render.sbRows c.vt).toList :=
  Render.restore_sb_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
    (Vt.renderable_init _ _) (Checkpoint.load_good h) (Checkpoint.load_renderable h)
    (Render.init_dims _ (Checkpoint.load_good h)).1 (Render.init_dims _ (Checkpoint.load_good h)).2
    rfl rfl hne

end Linger.Session
