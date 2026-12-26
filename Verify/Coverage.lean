module

meta import Theorems.Coverage
meta import ExactJSON.Derive

meta section

/-! # Verify.Coverage — coverage of code by claims

`Theorems.Coverage` checks the pure code's `@[csimp]` replacements and its fixed regression
fixtures at build time. This standalone check repeats that check and reads the pure
definitions from fresh sources, even with cached imports, then requires an explicit backing
entry for renderer/replay operations referenced outside their own module, and that the
program's code run each gated definition only through its gate (`Theorems.Coverage.gated`),
as the door runs the fit only through `Vt.fitWithin`. It imports ExactJSON's
`derive_json`, the syntax the pure sources derive their codecs with, so that it reads them.
Build the program first; `scripts/verify.sh` runs this after its build. -/

namespace Verify.Coverage

open Lean Elab Command
open Theorems.Coverage

def emitters : List (String × String) :=
  [("Replay.start", "start_faithful / drain_start / start_parts"),
    ("Replay.next", "next_faithful / next_bounded / next_progress / steps_storage"),
    ("Replay.Plan", "type abbreviation"), ("Replay.nextWith", "replay_cached / nextWith_eq"),
    ("Replay.Cache", "type abbreviation"), ("Replay.Cache.empty", "replay_cached / Cache.paint_eq"),
    ("Replay.Cache.fill", "replay_cached / Cache.paint_eq"),
    ("Replay.Cache.follow", "replay_cached / Cache.paint_eq"),
    ("Render.charsetAnsi", "component of Replay.start_faithful / drain_start"),
    ("Render.charsetsAround", "smap_charsetsAround / Replay.start_faithful / drain_start"),
    ("Render.cleanAnsi", "component of Replay.start_faithful / replay_keeps"),
    ("Render.crlfB", "Display.clean_crlf / Picker.frame_clean"),
    ("Render.csiB", "component of Replay.start_faithful / drain_start"),
    ("Render.csiNum", "component of Replay.start_faithful / drain_start"),
    ("Render.csiNum2", "Picker.csiNum2_bytes / Picker.repaints_changes / readies_holds"),
    ("Render.csiPlain", "Display.csiPlain_bytes / Picker.frame_clean"),
    ("Render.csiPriv", "component of Replay.start_faithful / drain_start"),
    ("Render.cursorAnsi", "component of Replay.start_faithful / drain_start"),
    ("Render.cursorPendingAnsi", "cursorPendingAnsi_feed_eq / Replay.start_faithful"),
    ("Render.digits", "digits_range / Mediation.noNl_digits"),
    ("Render.dropTrailingBlanks", "dropTrailingBlanks_subset / Listing.humanRow_printable"),
    ("Render.encodingAnsi", "Picker.enterAnsi_clean / Picker.enterAnsi_takeover / readies_holds"),
    ("Render.escB", "component of Replay.start_faithful / drain_start"),
    ("Render.escCharset", "Picker.enterAnsi_clean / Picker.enterAnsi_takeover / readies_holds"),
    ("Render.escSeq", "Picker.enterAnsi_clean / Picker.enterAnsi_takeover / readies_holds"),
    ("Render.modeSet", "Display.clean_modeSet / Picker.enterAnsi_clean / Picker.exitAnsi_clean"),
    ("Render.modesAnsi", "component of Replay.start_faithful / drain_start"),
    ("Render.mouseAnsi", "Picker.enterAnsi_clean / Picker.enterAnsi_takeover / readies_holds"),
    ("Render.originOffAnsi", "originOffAnsi_frame / Replay.start_faithful"),
    ("Render.parkAnsi", "parkAnsi_frame / quiet_park / Replay.start_faithful"),
    ("Render.penSgr", "component of Replay.start_faithful / drain_start"),
    ("Render.prologueAnsi", "component of Replay.start_faithful / drain_start"),
    ("Render.regionAnsi", "component of Replay.start_faithful / drain_start"),
    ("Render.rowAnsi", "rowAnsi_writes_row / Replay.rows_uncons / drain_start"),
    ("Render.rowPaint", "rowPaint_len_add_crlf_le_cost / Replay.cost_ofFitted / replay_trims"),
    ("Render.savedAnsi", "component of Replay.start_faithful / drain_start"),
    ("Render.slotAnsi", "component of Replay.start_faithful / drain_start / replay_restores"),
    ("Render.sbReplayBytes", "sbLines_budget / Replay.walk_bytes / Replay.start_faithful"),
    ("Render.sbRows", "outbox_exact / replay_history / history_resumes"),
    ("Render.tabsAnsi", "component of Replay.start_faithful / drain_start"),
    ("Render.unjoined", "component of Replay.start_faithful / drain_start / replay_restores"),
    ("Render.leaveFrom", "leave_titles_last / writes_stated / leave_canonical_all"),
    ("Render.textChar", "textChar_safe / Title.payload_safe / Listing.rowPieces_printable"),
    ("Render.utf8s", "utf8s_no_frame / Replay.text_uncons / utf8s_length_le"),
    ("Render.history", "history_framing / history_lines / history_records"),
    ("Render.screenText", "screenText_framing / screenText_lines / screenText_records"),
    ("Render.rowText", "subscriptions_exact / rowText_scrubbed / screenText_records")]

run_cmd
  let defs ← checkPureCode
  let mut fails : Array String := #[]
  IO.println s!"pure code: {defs.size} explicit definitions, csimp replacements checked"
  let found ← liftIO (runtimeEmitters defs)
  IO.println s!"program renderer/replay references: {String.intercalate " " found.toList}"
  for name in found do
    match (emitters.find? (·.1 == name)).map (·.2) with
    | none =>
      fails := fails.push s!"referenced `{name}` has no backing entry"
    | some why =>
      IO.println s!"  {name}: backed — {(why.take 60).toString}…"
  for (name, _) in emitters do
    if !found.contains name then
      fails :=
        fails.push s!"`{name}` is classified but no longer referenced; delete the stale entry"
  let ungated ← liftIO ungatedUses
  IO.println
      s!"gated definitions: {gated.length}, run other than through their gates: \
    {ungated.size}"
  for (name, target) in ungated do
    fails := fails.push s!"`{name}` runs `{target}`, which only its gate may run (`gated`)"
  let unreached ← liftIO unreachedParts
  IO.println s!"parts of the bundles that main does not reach: {unreached.size}"
  for part in unreached do
    unless statedOnly.contains part do
      fails := fails.push s!"the program runs no `{part}`, which a headline states"
  for part in statedOnly do
    unless unreached.contains part do
      fails := fails.push s!"`{part}` is listed as read by statements only, but the program runs it"
  for msg in fails do
    IO.eprintln s!"COVERAGE FAIL: {msg}"
  IO.println s!"FAILURES: {fails.size}"
  unless fails.isEmpty do
    throwError "runtime emitter classification or a call-site gate failed"

end Verify.Coverage
