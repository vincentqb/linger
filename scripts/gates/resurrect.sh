# A tmux-resurrect save is a source linger reads and never writes (`listed_unrecorded`,
# `adopt_exclusive`, `listing_exact`). These call-site gates tie its reader to the proved parser,
# the listing to `Resurrect.listed`, in the listings' order of names (`views_stable`), an attach's
# checkpoint to `Resurrect.adopt` and an exclusive create, holding the name's locks, and a kill's
# end record to `Resurrect.dismiss`; and the module names no call that writes, moves or deletes a
# file. Linger.Import.Suites.Interop hashes tmux's directory around every command, and is no IO
# theorem.
code_grep '^[[:space:]]+let content ← IO[.]FS[.]readFile path$' Linger/Import/WorldCode.lean >/dev/null \
  || fail "the save reader no longer reads the complete resolved save before parsing"
code_grep '^[[:space:]]+let panes ← IO[.]ofExcept [(]parseSave home content[)]$' Linger/Import/WorldCode.lean >/dev/null \
  || fail "the save reader no longer consumes the proved whole-save parser"
import_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Import/WorldCode.lean)"
# The import reads the one home, which a save's `~` stands for (`Paths.home`), and XDG_DATA_HOME,
# where tmux-resurrect keeps its saves when no other place has one, as linger reads a variable that
# names a path (`Paths.pathVar`, `Paths.readPath`, `Env.xdgOf`): one whose bytes are not UTF-8 is
# refused, naming it, and not taken as a foreign save that cannot be read, and `readable` refuses
# it before the chooser and `serve` draw or write anything. Linger.App.Suites.Manager and
# Linger.App.Suites.Serve run them with HOME not UTF-8, and Linger.Import.Suites.Interop with a
# relative XDG_DATA_HOME.
for tie in \
  'private def latest : IO [(]Option [(]System[.]FilePath × List Pane[)][)] := do let home ← Paths[.]home let data ← Paths[.]readPath Linger[.]Os[.]Env[.]xdgOf "XDG_DATA_HOME"' \
  '[|] [.]ok [(][.]ok found[)] => return found [|] [.]ok [(][.]error why[)] => throw [(]IO[.]userError why[)]' \
  'pure <[|] [(]data[.]value "XDG_DATA_HOME"[)][.]map fun data =>' \
  'def readable : IO Unit := do discard <[|] Paths[.]pathVar "HOME" discard <[|] Paths[.]xdgVar "XDG_DATA_HOME"'; do
  flat_has "$import_code" "$tie" \
    || fail "the import reads a variable that names a path other than as linger reads one: $tie"
done
# Adopting a pane only writes: it names no command that would start a session's program.
! code_grep '"(resume|start)"' Linger/Import/WorldCode.lean \
  || fail "the save reader starts a program; an attach of a pane writes its checkpoint only"
! code_grep '(IO[.]FS[.](writeFile|writeBinFile|removeFile|removeDir|removeDirAll|rename|createDir|createDirAll|hardLink|withFile|Handle[.]mk)|Os[.]Shell[.](replaceFile|writeFile|makeDirs?|chmod)|setAccessRights)' Linger/Import/WorldCode.lean \
  || fail "the save reader names a call that writes, moves or deletes a file; it writes only a checkpoint (Os.Shell.createFile) and an end record (Record.save)"
! code_grep '(^|[^[:alnum:]_])((Linger[.])?Import[.])?Resurrect[.](exportMs|commandMs)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell reads an import's wait by its name: read it through Linger.Import.impl, the import patient states"
# An export gives each live session's daemon the import's `exportMs`, which `patient` holds to the
# hang bound, to say where its program runs, and tries the locks of a saved session's name another
# process holds, as an offline reader holds them while it reads, again until then. An adoption and
# a dismissal try them again until the deadline their command gives, `Wait.heldNameMs` from its
# start.
for tie in \
  'def exportSave : IO String := do IO[.]ofExcept [(]renderSave [(]← snapshot[)][)]' \
  'private def snapshot : IO [(]List [(]String × String[)][)] := do let deadline := [(]← Os[.]Shell[.]monotonicMs[)] [+] Linger[.]Import[.]impl[.]exportMs let rows ← Inventory[.]localRows [(]waitMs := Linger[.]Import[.]impl[.]exportMs[)]' \
  'let some [(]_, panes[)] ← latest [|] return [[][]] return [(]Linger[.]Display[.]View[.]byName Linger[.]Display[.]listing[.]before [(]·[.]name[)] [(]Linger[.]Import[.]impl[.]listed records panes[)][)][.]map sourceRow' \
  'let contents ← capturedPane [(]← readArchive save[)] pane Paths[.]withSessionLockBy name deadline do match Linger[.]Import[.]impl[.]adopt [(]← recordsOf name[)] pane contents with [|] none => return [.]recorded [|] some ck => if ← Os[.]Shell[.]createFile Linger[.]Os[.]Env[.]fileMode [(]← Paths[.]ckptPath name[)] [(]Linger[.]Session[.]store[.]save ck[)] then return [.]written return [.]recorded' \
  'Paths[.]withSessionLockBy name deadline do let records ← recordsOf name if records[.]holds name then return false' \
  'for ended in [(]Linger[.]Import[.]impl[.]dismiss records name[)][.]endings do unless records[.]endings[.]contains ended do Record[.]save ended [(]flush := true[)] Linger[.]Import[.]impl[.]dismissal return true' \
  'let panes := panes[.]map fun pane => if pane[.]dir[.]isEmpty [|][|] [(]System[.]FilePath[.]mk pane[.]dir[)][.]isAbsolute then pane else [{] pane with dir := [(]origin / pane[.]dir[)][.]toString [}] return [.]ok [(]some [{] path, panes := named [(]panes[.]map [(]preparePane content panes[)][)] [}][)]'; do
  flat_has "$import_code" "$tie" \
    || fail "the save reader lost its proved listing, adoption, dismissal or export: $tie"
done
# An adoption refuses what the resumed session's daemon would refuse right after it finds the pane,
# before it reads the pane's capture or writes its checkpoint, decided as that daemon decides it, so
# that the refusal writes nothing: where the pane's directory is gone, no home (`Paths.home`,
# `Env.resumeIn`) or a HOME whose bytes are not UTF-8, and given no command, a SHELL whose bytes are
# not UTF-8.
flat_has "$import_code" 'let some pane := panes[.]find[?] [(]·[.]name == name[)] [|] return [.]none let present ← System[.]FilePath[.]isDir pane[.]dir unless present do discard <[|] IO[.]ofExcept [(]Linger[.]Os[.]Env[.]resumeIn name [(]← Paths[.]home[)] pane[.]dir present[)] if cmd[.]isEmpty then discard <[|] Paths[.]pathVar "SHELL" let contents ← capturedPane [(]← readArchive save[)] pane' \
  || fail "an adoption writes a pane's checkpoint before it refuses what its session's daemon would refuse"
# Captures belong to the adjacent latest save only. Freeze their revision across
# reading and extraction, and read the exact proved member to stdout. No saved command is run.
for tie in \
  'unless ← latestSave save do return none' \
  'metadata[.]byteSize[.]toNat ≤ 64 [*] 1024 [*] 1024' \
  'let text ← archiveOutput #[[]"-tzf", path[.]toString[]] [(]1024 [*] 1024[)]' \
  'let some member := contentMember pane [|] throw [(]IO[.]userError "invalid pane capture identity"[)] checkArchive archive match archive[.]members[.]filter [(]· == member[)] with' \
  'let text ← archiveOutput #[[]"-xOzf", archive[.]path[.]toString, "--", member[]] Linger[.]Import[.]impl[.]captureLimit checkArchive archive return some text' \
  'metadata[.]type == [.]file && metadata[.]modified == archive[.]modified && metadata[.]byteSize == archive[.]byteSize && [(]← latestSave archive[.]save[)]' \
  'pending[.]set [(]some [(]← Command[.]startLimited "tar" args limit[)][)] let output ← ended pending "pane capture archive"' \
  'return output[.]stdout finally Command[.]stop pending'; do
  flat_has "$import_code" "$tie" \
    || fail "a pane's capture lost its bounded reader or frozen archive: $tie"
done
# Configuration lookup and each archive read wait for an owned subprocess through one wait, for at
# most the import's `commandMs`, which `patient` holds to the hang bound, past which it says what
# timed out. Cleanup force-retires that
# group. readSave resolves the current symlink target each time.
for tie in \
  'match ← Command[.]tryStart "tmux" #[[]"show-options", "-gqv", "@resurrect-dir"[]] with [|] [.]ok job => pure job [|] [.]error [(][.]notFound _[)] => return none' \
  'pending[.]set [(]some job[)] let output ← ended pending "tmux configuration query"' \
  'def commandMs : Nat := Linger[.]Import[.]impl[.]commandMs' \
  'let deadline := [(]← Os[.]Shell[.]monotonicMs[)] [+] commandMs repeat if let some output[[:space:]]*← Command[.]poll pending then return output unless ← Os[.]Shell[.]nap deadline 10 do break throw [(]IO[.]userError s!"[{]what[}] timed out"[)]' \
  'finally Command[.]stop pending' \
  'let path : Except String String ← if let some dir[[:space:]]*← configuredDirectory then' \
  'return path[.]map fun path => let path := System[.]FilePath[.]mk path if path[.]isAbsolute then path else origin / path' \
  'let path ← IO[.]FS[.]realPath save let content ← IO[.]FS[.]readFile path'; do
  flat_has "$import_code" "$tie" \
    || fail "tmux discovery lost its polling deadline or child cleanup: $tie"
done
