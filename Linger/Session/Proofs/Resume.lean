module

import all Terminal.CoreCode.Vt
-- The claim names private `Vt` fields and composes module-private rungs, hence `import all`.
import all Linger.Session.Proofs.Checkpoint
import all Terminal.Proofs.Render
import all Terminal.Proofs.Render.Shows

/-! # Resume — the end-to-end claim, as one theorem

The other proof modules hold the rungs. This file states the thing the
program is *for*, by composing them:

> Kill a session's daemon. Reboot the machine. Reattach. The bytes the
> new client's terminal receives are derived from a checkpoint that
> round-trips exactly modulo parser quiescence, and replay restores the
> proved screen, ruler and history observations while leaving the receiver's
> parser in `ground` with no half-decoded character.

The two halves:

* **The checkpoint round trip** (`Checkpoint.load_save`): what `save` writes, `load` reads
  back, modulo the parser state a checkpoint deliberately drops.
* **The replay** (`Render.restore_quiesced_any`): the byte stream `restore`
  builds from that state leaves **any** emulator quiesced — the receiver's own
  parser state does not have to be assumed.

`Challenge.lean` part 8 states resume as a headline over the byte-array codec
(`resume_restores`), and the terminal package's replay headlines (`replay_restores` and
`replay_history`) state what a client's terminal then receives.

`resume_grid`, `resume_tabs`, and `resume_sb` prove value fidelity.
`resume_cursor_any` covers cursor position with origin mode off. Title and saved
cursor/pen fidelity still rely on fixtures. The fixture equivalence also
compares all three deferred-wrap flags, and socket checks exercise the next
glyph after replay. Decoded flags without a representable margin cell remain
outside that equivalence. Parser quiescence alone does not imply equivalence
under arbitrary future input.

The last section is the same statement with the subject swapped: `load`'s **output**
instead of `save`'s input, i.e. an arbitrary byte string off disk. Those three claims
(`resume_grid_of_load`, `resume_tabs_of_load`, `resume_sb_of_load`) carry no
`Good`/`Renderable`/`TabsOk` hypothesis at all, because the decoder establishes all three.
That is what validating the shape at the door buys, and the reason it is a *new* family
rather than a weakening of the one above is written there.
-/

namespace Linger.Session

open Terminal
open Linger.Session.Checkpoint (Ckpt load save)

/-- **Resume leaves any client quiesced.** A checkpoint, reloaded and replayed into **any**
client's terminal, leaves it quiesced: the parser is in `ground` with no pending UTF-8
sequence, whatever state the terminal was in — mid-escape, mid-OSC, mid-DCS, or holding a
half-decoded character. The reattaching client is always left ready for the application's
next byte.

It composes the stream's grounding prefix and stage guarantees: `restore`
**leads** with `ESC \` so a receiver in a string state resynchronises
(`Render.restore_grounds`). Cursor addressing clears partial UTF-8, and the
optional deferred-wrap stage finishes with complete SGR sequences
(`Render.restore_u8_zero`).

The hypotheses are the round-trip conjunct's, not the replay's. `hgood` is the
checkpoint validation's: `load` refuses a record that does not describe a `Good` screen, so
`load (save c)` is `none` for a `c` no live session could hold, and without the hypothesis
the claim would say that `load` accepts a record of `cols := 0`. `Vt.good_init`
and `Vt.good_of_liveReachable` give it for every real session.

**`hren`, `htabs` and `hh`** are there by the same mirror and for the same kind of
reason: the door also refuses a record whose grid is not the shape its dimensions
claim, or whose tab ruler is not the width of its screen, and the reader one whose history holds
a row wider than any screen, while the door lays out a history that is not laid out. This claim
does not read the grid — that is the cost the mirror imposes, named here rather than left for a
reader to discover, and `Vt.renderable_of_liveReachable`, `Vt.tabsOk_of_liveReachable` and
`Vt.historyLaid_of_liveReachable` discharge all three for any live session
(`Checkpoint.load_save_live`). -/
theorem resume_quiesced_any (c : Ckpt Vt.Vt) (w : Vt.Vt) (hgood : Vt.Good c.vt)
    (hren : Vt.Renderable c.vt) (htabs : Vt.TabsOk c.vt) (hh : Vt.HistoryLaid c.vt) :
    ∃ c',
      load (save c) = some c' ∧
        ((w.feed (Render.restore c'.vt)).pstate = .ground) ∧
        ((w.feed (Render.restore c'.vt)).u8need = 0) :=
  ⟨{ c with vt := c.vt.quiesce }, Checkpoint.load_save c hgood hren htabs hh,
    (Render.restore_quiesced_any _ w).1, (Render.restore_quiesced_any _ w).2⟩

/-- **Resume, the cursor, receiver-quantified.** The end-to-end cursor claim into *any*
client's emulator of the session's size, not only a fresh one. Of the session's modes,
`Render.restore_cursor_any` needs only DECOM off; of the receiver, `Good w`, `Renderable w` and a
decoder that holds no partial character, under which the repaint lays the grid out
(`Render.restore_placed_grid_any`). `hren`, `htabs` and `hh` are the round trip's: see
`resume_quiesced_any`. -/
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

/-- **Resume, the grid, end to end.** A quiescent checkpoint comes
back as the same record, and replaying it into a fresh emulator of the session's size reproduces
the session's screen exactly, cell for cell — on either screen (`Render.restore_grid_any`
dispatches on the alt flag) and for **any** height, the one-row screen included. `Good`/
`Renderable` are the invariants every live session satisfies.

`htabs` and `hh` are there for the round-trip conjunct (`Checkpoint.load_save_exact`), not for
the grid.
In the other direction, `resume_grid_of_load` below is this claim's conclusion
over an arbitrary byte string with **no** hypotheses at all. -/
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

/-- Non-vacuity: a real 80×24 checkpoint satisfies every hypothesis of `resume_grid`, so the
theorem is not vacuously true. -/
example :
    ∃ c : Ckpt Vt.Vt,
      c.vt.pstate = .ground ∧
        c.vt.u8need = 0 ∧
        c.vt.u8acc = 0 ∧ Vt.Good c.vt ∧ Vt.Renderable c.vt ∧ Vt.TabsOk c.vt ∧ Vt.HistoryLaid c.vt :=
  ⟨{ vt := Vt.Vt.init 80 24, cwd := "", fields := [] }, rfl, rfl, rfl, Vt.good_init 80 24,
    Vt.renderable_init 80 24, Vt.tabsOk_init 80 24, Vt.historyLaid_of_liveReachable (.init 80 24)⟩

/-- **Resume, the tab ruler.** A quiescent checkpoint comes back as the same record, and
replaying it into a fresh emulator of the session's width installs the session's tab
ruler. `hvtabs` is the ruler-length hypothesis `Render.restore_tabs_any` explains:
`Good`/`Renderable` do not carry it. It is reachable from disk, though: the decoder checks
it (`Checkpoint.load_tabsOk`), which is what `resume_tabs_of_load` below rests on; here it
stays a hypothesis because this claim's subject is `save`'s input.

`hren` and `hh` are the round trip's rather than the ruler's (`Checkpoint.load_save_exact`). -/
theorem resume_tabs (c : Ckpt Vt.Vt) (h : c.vt.pstate = .ground) (h8 : c.vt.u8need = 0)
    (ha : c.vt.u8acc = 0) (hgood : Vt.Good c.vt) (hren : Vt.Renderable c.vt)
    (hvtabs : c.vt.tabs.size = c.vt.cols) (hh : Vt.HistoryLaid c.vt) :
    load (save c) = some c ∧
      ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).tabs = c.vt.tabs := by
  refine ⟨Checkpoint.load_save_exact c hgood hren hvtabs hh h h8 ha, ?_⟩
  exact
    Render.restore_tabs_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
      (Render.init_dims _ hgood).1 hvtabs

/-- Non-vacuity at the degenerate height: `resume_grid` genuinely covers a **one-row** screen,
the case a hypothesis `0 < rows - 1` would exclude — the grid of an 80×1 session is reproduced. -/
example :
    ((Vt.Vt.init 80 1).feed (Render.restore (Vt.Vt.init 80 1))).grid = (Vt.Vt.init 80 1).grid :=
  (resume_grid { vt := Vt.Vt.init 80 1, cwd := "", fields := [] } rfl rfl rfl (Vt.good_init 80 1)
      (Vt.renderable_init 80 1) (Vt.tabsOk_init 80 1)
      (Vt.historyLaid_of_liveReachable (.init 80 1))).2

/-- **Resume, the scrollback.** A quiescent checkpoint comes back as the same record, and
replaying it into a fresh emulator of the session's size installs the session's history above
the screen — oldest first, each row at the session's width, trimmed from the oldest end to the
byte budget.

`.toList`, not `.sb`: a ring that has wrapped and a ring built from
index 0 are the same history in different records, and `Render.restore_sb_any` explains why
comparing the records instead would be a false claim about a true capability.

`hne` is the branch, not a restriction smuggled in: with nothing to replay `restore` emits no
`ED 3` and the client keeps its own scrollback, which is `Render.restore_sb_keeps_of_empty`
rather than a weaker form of this. Dropping `wRing` from `save` breaks the *first* conjunct,
since a checkpoint that does not carry history cannot restore one.

`htabs` and `hh` are the round trip's, not the ring's. Note what the decoder does **not** check:
the ring's rows against the screen's width. `Vt.resize` leaves them at their old width, so no
decoder may demand `RowOk v.cols` of them — see `Render.restore_sb_exact`'s `hrok`, which stays
unreachable from disk by construction. -/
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

/-! ## Resume over an arbitrary byte string

The claims above take `save`'s **input** as their subject, so their `Renderable`/`TabsOk`
hypotheses cannot be discharged by the decoder: the only bridge to it is
`Checkpoint.load_save_exact`, whose *conclusion* is the round trip and which is itself
gated on those hypotheses, so discharging them through it would be circular. The payoff of
validating the shape at the door is therefore not a weakening of the
family above but a **new** one, whose subject is `load`'s output:

> whatever bytes are on disk, if they load at all then replaying them reproduces the
> screen, the ruler and the history they describe.

No `Good`, no `Renderable`, no `TabsOk`, no quiescence, no `save` — only `load l = some c`,
for an arbitrary `l`. The grid and ruler halves rest on what `load` establishes about both
(`Checkpoint.load_renderable`, `Checkpoint.load_tabsOk`).

**The `ofDecoded` rung deliberately adds no statement to this family.** Every claim here is
expressible from `Checkpoint.load_good`/`load_renderable`/`load_tabsOk`; what the
rung supplies on top — `Checkpoint.load_live`, i.e. that a decoded screen is in the closure
the `Render.restore_*_reachable` theorems quantify over — is only *needed* where the
closure is the hypothesis of an induction, and the one induction in the tree that takes it
is the daemon's (`Session.run_vt_live`). So the rung's payoff is the section "Resume at the
daemon" of `Linger/Session/Proofs/Session.lean`, not another rung here. Where it would help
locally is proof size: with `load_live` the three claims below could reach
`Render.restore_grid_reachable` and its siblings directly, receiver-quantified, instead of
threading four hypotheses into the `_any` forms — a change with no effect on any statement. -/

/-- **Resume, the grid, from disk.** Any byte string that loads, replayed into a fresh
emulator of the checkpoint's size, reproduces the checkpoint's screen cell for cell.
`Checkpoint.load_good` and `Checkpoint.load_renderable` discharge every hypothesis
`resume_grid` has to ask for. -/
theorem resume_grid_of_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).grid = c.vt.grid :=
  Render.restore_grid_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
    (Vt.renderable_init _ _) (Render.init_dims _ (Checkpoint.load_good h)).1
    (Render.init_dims _ (Checkpoint.load_good h)).2 rfl rfl (Checkpoint.load_good h)
    (Checkpoint.load_renderable h)

/-- **Resume, the tab ruler, from disk.** The ruler half, likewise —
`Checkpoint.load_tabsOk` discharges the hypothesis `resume_tabs` has to ask for. -/
theorem resume_tabs_of_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).tabs = c.vt.tabs :=
  Render.restore_tabs_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
    (Render.init_dims _ (Checkpoint.load_good h)).1 (Checkpoint.load_tabsOk h)

/-- **Resume, the scrollback, from disk.** The history half. `hne` is the same branch
`resume_sb` has (an empty history leaves the client's own scrollback alone,
`Render.restore_sb_keeps_of_empty`) and is not a hypothesis the decoder could discharge —
it is a property of the checkpoint's content, not of its well-formedness. -/
theorem resume_sb_of_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c)
    (hne : (Render.sbRows c.vt).isEmpty = false) :
    ((Vt.Vt.init c.vt.cols c.vt.rows).feed (Render.restore c.vt)).sb.toList =
      (Render.sbRows c.vt).toList :=
  Render.restore_sb_any c.vt (Vt.Vt.init c.vt.cols c.vt.rows) (Vt.good_init _ _)
    (Vt.renderable_init _ _) (Checkpoint.load_good h) (Checkpoint.load_renderable h)
    (Render.init_dims _ (Checkpoint.load_good h)).1 (Render.init_dims _ (Checkpoint.load_good h)).2
    rfl rfl hne

end Linger.Session
