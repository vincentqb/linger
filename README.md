# linger

Persistent terminal sessions for Linux and macOS.

Install [elan](https://github.com/leanprover/elan) and clang (on Linux also
binutils `ar`), then run from this checkout:

```sh
./lake build
mkdir -p ~/.local/bin
ln -sf "$PWD/.lake/build/bin/linger" ~/.local/bin/linger
export PATH="$HOME/.local/bin:$PATH"
linger attach work
```

Press **Ctrl-\\** to detach; run the same command to reattach.
An attached terminal that stops reading or reads slowly, one stopped or behind a slow link, is never
cut off: once its daemon owes it more than 256 KiB of output, some of it a second old, or more than
4 MiB however new, the daemon drops the output it has not written, and when the terminal reads again
repaints the session as it then stands, its history included, as an attach does, so that the
terminal shows the session as it is rather than what it printed seconds before. One that stops for
less is written all it is owed, and the session's ending is never dropped.
A command that asks a session's daemon for something waits until it answers, however long the
daemon is stopped, stuck or as full of clients as it can be, and asks again when it loses the
connection before the answer. After a second it says so once: `no answer from session 'NAME' yet;
waiting for it`, when it has asked for nothing that changes the session, or `asked session 'NAME',
which has not answered yet; waiting for it`. Ctrl-C leaves it, or, at an attach that is not
read-only, where Ctrl-C goes to the program, the detach key, and `timeout 5 linger ...` bounds it
in a script. Only a view goes on without the daemon: `ls` lists its session with the status `?`.
A daemon serves 64 clients at once and keeps 32 of those that only look, the read-only attaches and
`serve`'s watches first and then the `linger wait`s, so that whoever types, sends, captures or kills
finds a place however many look. One that watches past them is refused, `32 clients already watch
this session`; a `wait` past them looks at the session once a second, and answers as the others do.
What you type at an attach, Ctrl-C included, goes straight to the process that holds the session's
program, and so reaches the program while the rest of the session is busy, stopped or starting
again, from the start of the attach, before it shows the session. Once the program has 4 MiB of it
yet to read, the client holds up to 1 MiB more and then reads its terminal no further, so that a
paste waits there, as it waits on any slow program, and none of it is dropped; a detach key typed
behind such a paste waits with it, and a signal still ends the client. As it leaves, the client
gives its daemon 10 s in all to take what it holds and, once it held that much, reads what its
terminal still holds, so that none of it reaches the shell that ran the attach, and says `N bytes
typed for 'NAME' were not sent: its daemon did not take them in time`.
A terminal that takes nothing holds up none of this: once it has 64 KiB yet to take of what the
session shows, the client reads the session no further and waits for nothing of it, so that what
you type still reaches the program and the detach key still detaches. Nor does another program
that reads or writes that terminal: the attach opens it again for itself, where it may, so that
none of its reads and writes there waits. When you leave, the client drops what the terminal has
yet to take, and when the session ends it first gives the terminal 10 s to take the last of what
the session showed. The handback and what linger says after it then have 10 s of their own: a
terminal that takes them in that time, however little it took before, is handed back whole and
told how the attach ended, and one that takes nothing holds the attach about 20 s at most, its
settings put back all the same.
An attach starts no thread once its terminal is raw, and hands the terminal back without starting
a process or a thread, so that an attach whose process can start no more, at its limit of
processes, still detaches and leaves the terminal as it found it; any other command that cannot
start a thread it needs fails, saying so, rather than ending abruptly.
`linger --help` lists commands, the statuses a session shows and the exit codes.
A command takes its options before its operands, each at most once and none with an argument, and
`--` ends them, so a session name that starts with `-` follows it, as `linger kill -- -x`; a new
session's name never starts with `-`, and a size is written in plain decimal. Help and the version
go to standard output and exit 0, and a usage error goes to standard error and exits 2.
`linger --version` prints, on its first line, what linger is, as `linger 0.1.0 build N serve 1`:
its version, its build, the step of linger's history it was built at, and the protocol version its
`serve` speaks; then the socket and state directories it uses. linger keeps them its user's alone:
every directory it makes there is 0700 and every file it writes there 0600, whatever the umask, and
a session's daemon listens on three Unix sockets in the socket directory and on no IP port.
[Configuration recipes](recipes/README.md).

## Command endings

A shell that marks its prompts and commands with OSC 133 reports each command's ending: until
you look, `linger ls` shows the command and its status, as `make test: exit 2`, and
`linger ls --porcelain NAME` reports them as `lastcmd` and `lastexit`. fish marks them by itself;
for zsh, add to `~/.zshrc`:

```zsh
autoload -Uz add-zsh-hook
_linger_precmd() { print -n "\e]133;D;$?\a\e]133;A\a" }
_linger_preexec() { print -nf '\e]133;C;cmdline=%q\a' -- "$1" }
add-zsh-hook precmd _linger_precmd
add-zsh-hook preexec _linger_preexec
```

A command's ending is no session status: `✓` and `✗` stay for the session's own program.

## Resuming

`linger resume NAME`, or an attach to a saved session, opens your shell where the session was, on
its saved screen, and starts none of its programs. Once you attach, the command that was running is
at the prompt, typed once, and runs when you press Enter; type anything first and it does not come.
The line is what the system says ran in the foreground, on Linux, and never what the session's
output says. It is saved with the session: within a minute of any output, as you detach and as the
session ends. A command that runs at the first prompt before you attach, as one a `send` types,
withdraws it, and a shell that takes no pastes, such as dash, gets none.

For Claude Code, Codex and Kiro's V3 the line names the conversation that was open, whichever it was
started with: `claude --resume ID`, `codex resume ID` or `kiro-cli chat --resume-id ID`, with the
options it had and without the message it began with. On Linux linger finds the ID where each tells
it: `~/.claude/sessions`, the file of its conversation that Codex holds open, and
`~/.kiro/session-leases`.

## Attention

`linger ls --summary` prints how many sessions ask for you, as `2⚑`, and how many have output you
have not seen, as `1∙`, the way a prompt shows them ([recipes](recipes/README.md)); a client
attached to a session shows the same counts in its title, once a second. A session's
daemon writes what it saw to its end record, which the count reads while the socket the session's
program notifies is open, which shows that the session has not ended. The daemon of a session that
just ended, that has no such socket, as one linger took over, or whose record does not say, is
asked, and `ls --summary` waits up to 10 s for it, all such daemons together, since it has no
unknown count to show: a stopped or hung daemon makes it take that long. A title gives them a
second, and counts a session whose daemon has not answered as it last did.

## Waiting

`linger wait NAME...` waits for each session's program to end and exits with its status, as a
shell's `wait` does. When a session's daemon listens in another socket directory over the same
state directory, where `wait` cannot reach it, `wait` looks at the name once a second until the
session ends, and reads how from its end record. It takes no time limit:
`timeout 5 linger wait NAME` exits 124 when the time runs out first, as `timeout` does, and
leaves the session running.

`linger ls NAME...` lists each name's session as `ls` lists it. A name whose session's program
ended with nothing saved, which `ls` no longer lists, it lists by how the program ended, as
`ended (status 3)`, with nothing unread, since an attach would start a new session; of a name with
neither, such as one whose save a kill discarded, it says no session and exits 127.

With no daemon to answer, every command reads what a name keeps, newest first: its checkpoint, its
final screen, its end record, then a tmux-resurrect pane of its name. `wait` exits 128 plus the
signal that saved a session; 125 for a checkpoint whose end record does not say how it ended,
saying that `linger resume NAME` runs it again; as the program did for an ending, 125 when nothing
says how; and 127 for a pane, which is no session, and for a name of which a kill discarded what
it kept, saying so. A kill discards the newest of what the name keeps and exits 0: a saved
session, after which the name keeps nothing; the screen of an ended session, keeping how it ended;
how a program ended, when that is all the name keeps; or a pane, which it hides. Once the name
keeps nothing, a kill finds no session and exits 127.

Only the system saying that no file is there (`ENOENT`) means that a name keeps nothing; a file
linger cannot load is never taken for none, and stays as it is. A checkpoint whose bytes do not
decode, or that a newer linger wrote, which the message names, is refused by `resume`, `start`,
`attach` and `capture`, which start nothing and exit 1; one that could not be read is refused
alike, in the system's words, with 125. So is a name whose entry in the state directory's
`names/` holds no session ID, exit 1, or could not be read, 125, by every command that names it.
`linger ls` says, a line each on standard error, which entries it could not read, lists no row
for them and then removes nothing, and which sessions it keeps whole though no name leads to
them; its exit status stays as the listing has it.

Everyone waiting hears how a session ended as soon as its program does, and from then on no listing
shows it running, however slow the disk is. linger ends no program by itself, however long one
takes. `linger kill NAME` asks the program to end as closing its terminal would, with SIGHUP to its
process group, and answers once it has ended, so a program that saves its work on SIGHUP saves all
of it. After a second the kill says what it waits for; leaving it, as with Ctrl-C, leaves the
program ending. A second `linger kill NAME` ends the program by force, with SIGKILL.

A signal to a session's daemon, as a host that shuts down sends, saves the session at once, to
resume, and hangs its program up as a kill does; no such signal ends a program by force. The
session keeps its name until the program has ended. As in any terminal, a job that ignores SIGHUP,
as `nohup` starts one, and a job in a process group of its own, as an interactive shell starts each
in the background, outlive the program and its session unless the shell ends them.

A program that a signal from outside linger ended, Ctrl-C at its terminal included, or whose end
linger did not see, leaves its session resumable, whether or not anyone saw it end: `ls` lists it
as `(resumable, killed by signal 2)`, with nothing unread, and `wait` exits 128 plus the signal. An
attach runs it again, a read-only one shows it and keeps it, `start` refuses its name, and
`linger kill NAME` discards it, keeping how it ended. A program that exited by itself leaves its
result, which an attach at a terminal shows and then discards; a read-only attach, an attach
through `serve` and a table show it and keep it.

Two processes are a session's daemon. Its holder keeps the program and its terminal, reads one and
writes the other, gives the program what is typed and sent, and decides nothing; its worker, the
holder's child, keeps the screen, the files and the clients and answers every other command. A
worker that ends, by an error, a crash or a signal that nothing can hear, costs its clients their
connections and nothing else: the holder starts another, which goes on from the last round the first
one finished, with everything the program wrote and was typed, each once and in order, and with the
session saved again at once. A command that had yet to hear from the first one asks the next, and an
attached client attaches to the next by itself and shows the session again, as `serve`'s watch of a
screen and its table do, ending, its connection
lost, only once three workers in a row ended before they had shown it whole. No worker dumps a core,
which would hold the next one up. Once two in a row
failed, ending within ten seconds of their start or before they served, the next one starts after a
tenth of a second, which doubles while they keep failing, up to a second, and runs the holder's own
binary and the one that last served in turn. A worker takes what waited for it as it began one piece
at a time, so output or a notification at which three workers in a row ended is known, and passed
over, as the log says. A worker that falls behind a program slows it, as any terminal does, but for
a second at once at most: the holder reads 64 KiB ahead of its worker, leaves what the program then
writes in its terminal, and after that second reads on, though the worker is stopped or starved,
until one catches up. It keeps for them the 4 MiB the program wrote last, and the session shows the
line `[linger skipped some output here]` in place of the older output it did not keep, or of output
passed over. A worker that hangs keeps no session either: the holder waits ten seconds of its own
running for a worker to say that it is there, to take what the program wrote, or to answer once
someone comes to the keyboard, as an attach or a send does, and then ends it as one that crashed. It
waits twice as long for each worker after one it ended so, up to 160 seconds, and ten again once one
gets somewhere. For
the next worker the holder keeps in memory, and in no file, the session as its worker last packed it
and what the program wrote and was sent since, a megabyte or little more while its worker keeps up,
and, of what is typed, what the program has yet to read. A holder never changes while its
program runs, and one that ends, as by SIGKILL, takes its program's terminal with it: its worker
saves the session to resume and tells nobody that it ended, so `ls` lists it as `(resumable)`, and
`wait` exits 125.

A daemon that the host's pressure keeps from polling, or from reading or writing its program's
terminal, ends no session: it keeps what it read and tries again after a nap of a tenth of a
second, which doubles while the failures last, up to a second, so the program at worst pauses while
its output goes unread. It still hears a stop signal and its program's end meanwhile. Its log tells
the first failure, then a line a minute at most with how many failed since, and that its loop runs
again once it does.

`start` answers once its program runs. It waits for no save, the first of which follows, but for
two small writes: that the session runs, and that the final screen its name kept is gone. However
slow the disk is, nothing starts before both are in place: a start, a resume or an attach that has
waited 30 s for its session exits 124, and one that goes before that, as at Ctrl-C, has called it
off. A start or a resume of a name whose session just ended waits up to 10 s for what still holds
the name, that ending's last writes or a program that a signal to its daemon hung up, and then
exits 1, saying so.

A session tells how its saves go. While its last save failed, `ls` lists it with `(save failed)`
after its state, and while a save it asked 5 s ago or more has not landed, with `(save late)`, a
failure first; its glyph and its attention stay as they were, and a failed save is tried again at
the next interval. The next save that lands clears both. `ls --porcelain` and `sessions/list`
report them as `savefailed` and `savelate`, and as `lastsave` when the last save that landed was
asked, in seconds since the epoch, once one has; an upgrade carries them.

## Capture

`linger capture NAME` prints a session's screen, and `--history` its scrollback too. What it prints
depends on neither timing nor who was attached. A live session's daemon answers it. When a program
ends by itself, everyone waiting hears how it ended at once, however slow the disk is. The daemon
then leaves the screen the program left as the name's final screen, and answers for the name itself
until that screen is on disk, so a capture shows it from the ending until the next session takes the
name, by a start or a rename, or a kill discards it. A kill leaves none, so a capture after a kill
finds no session. A capture that meets a daemon as it ends, one that goes before it answers, is
answered as if it came after the ending: it looks at the name again while the ending holds it. A
name held for 45 s with no daemon answering gets the answer `wait` gives one, no answer, with status
125. An attach, or a `serve-table`, that meets a daemon as it ends, one that hangs up before it says
what it is or closes the attach before it lets it in, looks at the name in the same way, then shows
the screen the program left and says how it ended, as one that came after the ending does; a name
held for 45 s with no daemon saying what it is refuses the attach, saying why.

Another linger reading a session's files holds its name while it reads, which a loaded host
slows. A command that reads them waits for it: `ls --resurrect` and `ls --summary` up to 10 s, and
`ls NAME`, an attach, a kill of a saved session, a rename onto the name, and the resume or kill of
a saved tmux pane up to 45 s. A plain `ls` waits as long as it waits for daemons, 2 s, and then
lists the session as live with its status `?`.

## Sending

`linger send NAME TEXT` types its text into a session, and `linger send NAME -` its standard input,
byte for byte, until that input ends. It types where an attach does, at the session's keyboard,
which its holder keeps, so a worker that is stopped, killed or upgraded meanwhile neither holds it
up nor loses any of it. A send exits 0 once the holder has all of it, for the program to read after
what was typed before. The holder takes no more while the program has 4 MiB yet to read, so a longer
send waits for the program, saying so.

When the program ends first, a send exits 1, saying `session 'NAME' ended: its program was given N
of the M bytes sent`, or 127 when that is none, as where no session has the name. What ends the
program, as `exit` ends its shell, was given to it, so its send exits 0, a `send -` once its input
ends, or 1 at a byte more, which nothing is left to read. A send exits 125 only when the holder is
killed under it, `lost session 'NAME': what was sent may or may not have reached it`.

A session that a daemon of build 606 or earlier keeps has no keyboard. A send first moves it onto
this linger, as an attach does (see Upgrades), and exits 1, typing nothing and saying why, when it
cannot, or when that leaves the session no keyboard, as one that builds 607 to 609 started.
`session/send` answers as `send` exits, with what it said.

## A Lean library

`Linger.App.Api` gives each command as a Lean function with typed arguments and results: what the
command found, whose answer is its exit status, and what it shows, a listing's records or a
capture's bytes. It works in the namespace its caller names, writes nothing to standard output or
standard error, tells what it says to its caller, and reaches a remote host only through a
transport its caller passes. Its `wait` takes a deadline, since a Lean caller cannot run
`timeout` around a call. Its `listening` says what linger's processes of the namespace, the
caller's and each live session's daemon, listen on or are bound to: each daemon listens on its
session's Unix socket and, when it could bind it, is bound to the one its program's `sd_notify`
reaches, and no linger process listens on an IP port. The command line parses its words into such
a request and renders the reply.

## JSON-RPC

`linger serve` speaks linger's operations as JSON-RPC 2.0 on its standard input and output, one
JSON value a line, for a client that runs it as a child with pipes, through
[ExactJSON](https://github.com/vincentqb/exact-json) and its JSON-RPC, which reads each line and
writes its response. It reads a line as any JSON text, RFC 8259's, nested at most 64 deep:
whitespace between tokens, object keys in any order, a number with a fraction or an exponent and a
string's characters as themselves or escaped in either case, so `{"jsonrpc": "2.0", "id": 1, …}` is
the request `{"id":1,"jsonrpc":"2.0",…}` is; a key given twice makes no JSON text, and neither does
the escape of a lone surrogate, such as `"\ud800"`, which names no character. Every line it
writes is canonical JSON, the one text ExactJSON writes of a value: no whitespace, object keys in
increasing code-point order, integers in decimal with no leading zero, no `+` and no `-0`, and a
string's characters as themselves but `"`, `\`, the C0 controls (below U+0020), DEL and the C1
controls (U+007F to U+009F), U+2028 and U+2029, each with its one escape (`\"`, `\\`, `\b`, `\t`,
`\n`, `\f`, `\r`, otherwise `\u` and four lowercase hexadecimal digits). A request reads
`{"id":1,"jsonrpc":"2.0","method":"sessions/list","params":{}}`: its `id` is a string, a number or
null, which its response carries back as ExactJSON writes its value, `2.50` as `2.5`, and its
`params` the object of its named arguments, `{}` when left out; a member JSON-RPC does not define is
ignored, and so is a member of `params` its method does not define. A message without an `id` is a
notification, which gets no response. A line may hold a batch, an array of messages, which gets one
array of the responses to its members, in order, and none when they are all notifications. A line's
response waits for each request it holds, whatever other lines and updates come between, and a line
performs at most 64 requests; `serve` reads a line only while the requests its lines performed that
are unanswered, but the at most 16 that open a watch, an attach or a table, the messages waiting to
be written, the keys and sizes sent as notifications that wait for their session, and the attaches
and tables let go whose keys are still being typed are fewer than 64 together. While a line it
read has yet to be answered, `serve` writes the notification `serve/pending`, its params `{}`, each
time it wrote nothing for 30 s, since the connection began, since its last line or since its last
notice, so that a client awaiting an answer that may take hours, as a `session/wait`'s, tells a
live connection from a lost one.

Each error is JSON-RPC's object, its `code`, its `message` and, when it says why, its `data`, and
changes nothing. A line that is no JSON text, such as
`{"id":1,"jsonrpc":"2.0","method":"sessions/list"`, cut short, or one longer than 1 MiB, gets
-32700, `Parse error`, with id null, its `data` ExactJSON's reason and the byte where the text stops
being JSON: `{"message":"the text ends early","offset":48}`. A JSON value that is no request, such
as one without `"jsonrpc":"2.0"` or whose `id` is an array, and an empty batch get -32600, `Invalid
Request`, with id null. A method `serve` does not know gets -32601, `Method not found`, and params
its method does not read, a member missing, a value of another type, such as `1.0` where an integer
belongs, or `null` for a member it may leave out, get -32602, `Invalid params`, its `data` why:
`session/resize: cols: expected a natural number, found decimal 1.0`. The handshake's messages,
each subscription's request and each control of an attach or a table, whose answer comes after the
batch's, are messages of their own, and a subscription is a request, with an id: one in a batch
gets -32600, its `data` saying so, as does each request of a line past its 64, `a line performs at
most 64 requests`.

The client sends `initialize`
with the `protocolVersion` it speaks (`"1"`) and `clientInfo`, its `name` and optional `version`,
gets the version, the methods and the notifications it may send in `capabilities` and `serverInfo`,
`{"build":N,"name":"linger","version":"0.1.0"}`, N this binary's build, a JSON integer, as
`linger --version` prints it, and sends the `initialized` notification; before that every other
request gets error -32002, `not initialized`, with no `data`. An `initialize` in a version `serve`
does not speak gets -32602, its `data` the versions it speaks, and one without `clientInfo`, or
whose name is not clean text, holding a control character or more than 255 bytes, gets -32602, its
`data` why. A session a
client's request starts, by `session/start` or by a `session/attach` that starts one, records the
client's name as its starter, `started_by`; one the command line starts records `cli`. Each method is one command's request: `sessions/list` (optional `names`),
`session/start` (`name`, `program`, optional `args`), `session/resume`, `session/send` (`name`,
`data` in base64), `session/detach`, `session/kill`, `session/rename` (`name`, `new`),
`session/capture` (`name`, optional `history`), `session/resize` (`name`, `cols`, `rows`) and
`session/wait` (`name`). `session/kill` answers once the session's program has ended, however long
that takes, and a second one ends it by force, as `linger kill` does.
`sessions/subscribe` lists the sessions as `sessions/list` does and opens
a subscription named by its request's id: from then on `serve` lists them one second after its
last listing ended, and whenever its records differ from what the client was last told, read
without `idle` and `lastout`, the clock's readings, sends `sessions/changed` with that id, the
records that differ and the names that
went, the latest when the client reads late, never a backlog; `sessions/unsubscribe`
(`subscription`) closes it. A connection holds one at a time, under an id no other subscription
holds: `sessions/subscribe` while one is open, or under the id of a watch, an attach or a table the
connection holds, gets the answer `notDone` and changes nothing. A result carries the answer the
command would exit with, as `{"answer":"done","code":0}`, with what it shows: a listing's `records`,
a capture's bytes in base64 as `data`, how a session ended as `ending`, and what the command said as
`said`, its last 32 lines, with `saidDropped` counting the rest.
`ls --porcelain` prints exactly the records `sessions/list` sends, one canonical JSON object a line,
each flag, such as `running`, a JSON boolean, each count, such as `pid` or `wire`, the wire
protocol level the session's daemon speaks, a JSON integer, every other field a string, and each
key and string clean text, printable, so it holds no character ExactJSON escapes but `"`, `\`,
U+2028 and U+2029; linger's own chooser reads them, each line as any JSON text, as `serve` reads a
request. A daemon a linger before step 242 started
names its wire level `protocol`, which linger reads as `wire`: its record holds `wire` and no
`protocol`, and an attach or a watch checks that level as any other. A live session's record holds
`started_by`, the name its starter gave, written once when it started and never changed: an
attach, a detach, an upgrade and a resume of its checkpoint keep it, and a session saved or ended
lists by its end record, which holds none. A `name@host` session reaches its
host's `serve`, as on the command line. Once its standard input ends, it ends its watches and writes
the response of every line it read, each once its requests answer, and the end of every watch,
answering each control that awaits its session or its host as they answer it, or, 10 s after input
ended, that no answer came, then exits; only a failed or closed output ends it first, or one that
takes nothing for 10 s once input ended. A client that reads slowly is never cut while its input
is open. An input that cannot be read ends as one that ended does, and `serve` then says why and
exits 1.

A client with no terminal of its own follows a session's terminal as rows. `session/screen`
(`name`) attaches to the session read-only, as `attach --read-only` does, and answers with its
screen: `rows`, each `{"line": 3, "text": "...", "spans": [[5, {"fg": 1, "bold": true}], ...]}`,
whose text is what `capture` prints for that row and whose spans are runs of `[length, pen]`
over its characters, a pen giving `fg` and `bg` (a palette index or `"#rrggbb"`) when not the
default and each of `bold`, `dim`, `italic`, `underline`, `blink`, `reverse` and `strike` that is
set; the `cursor`, `{"x", "y", "visible"}`; and the window `title`. From then on, after the session
writes, `session/screen/changed` brings the client's copy to the screen: the `rows` that changed,
the numbers of the lines `removed` when the screen shrinks, and the `cursor` and `title` when they
changed, the latest when the client reads late, never a backlog. `session/history` (`name`) sends
`session/history/changed` with the `lines` that scrolled off the top of the screen since its last
update, in the same form, and how many it `dropped` before them, at most 1000 between two
updates. A watch that falls behind its session, so that the daemon drops the output it owes the
watch, reports the lines that left meanwhile that the daemon's repaint still holds and counts the
others in `dropped`, never a line twice. A watch follows its session's terminal at
its size: when that size changes, the daemon repaints the terminal to it at the new size, after the
output it was sent, and a history's watch reports the rows the change pushed into the history,
which it was never sent as output. A screen's watch goes on when its session's worker ends, as an
attach does: its updates then bring the client's copy to the screen the next worker serves. A
history's watch ends with that worker, its last update carrying `closed` with the answer `notDone`,
since the next worker's repaint does not say how many rows entered the history meanwhile. Each
update names its subscription, the id of the request that
opened it, and the last, when the session ends, carries `closed`, the result of the watch's
request: the answer its ending gives, how the session ended as `ending`, and what the request said
as `said`; a watch whose session ends before its first look answers its request with that result.
`sessions/unsubscribe` closes either. A connection holds at most 16 watches, attaches
and tables, each under an id no other subscription holds: one past them, or under such an id, gets
the answer `notDone` and changes nothing. Updates go first come, first served: one that comes due
waits behind at most one update of each other subscription, however much their sessions print and
however slowly the client reads.

A client that is a terminal attaches to a session as `linger attach` does. `session/attach`
(`name`, optional `readOnly` and `command`) attaches, writable unless `readOnly`, starting the
session under the name with `command`, or the shell, when none holds it, and with no size of its
own until the client gives one; it answers `done`, and from then on
`session/output` (`subscription`, `data`) carries in base64 exactly the bytes the session's daemon
sends an attach client: the synchronized repaint, then the output as it comes, and another repaint
when the session's worker ended and the next one serves. `session/input`
(`subscription`, `data` in base64) types into the session, `session/keys` (`subscription`,
`events`) types key events into it, `session/resize` (`subscription`, `cols`, `rows`) gives it the
client's size, and `session/detach` (`subscription`) ends the attach; the session runs on. Until it
gives a size, the attach follows the session's terminal at its size, and the daemon repaints the
terminal to it whenever that size changes; once it gives one, its client's terminal lays the screen
out itself and keeps its own history, and no other client's resize repaints it. The command a resume
puts at the prompt comes once an attach gave a size, if it typed nothing before. An event
is a key, `{"key":{"name":"enter"}}`, named as a character it types or as one of `enter`, `tab`,
`backspace`, `escape`, `up`, `down`, `right`, `left`, `home`, `end`, `pageUp`, `pageDown`,
`insert`, `delete` and `f1` to `f12`; a mouse event,
`{"mouse":{"action":"press","button":"left","col":0,"row":0}}`, its action `press`, `release` or
`motion`, its button `left`, `middle`, `right`, `none`, `wheelUp` or `wheelDown`, its cell counted
from 0, as a frame's cursor counts it, and, when the client knows it, its position in pixels, `x`
and `y`; or a paste, `{"paste":{"text":"…"}}`; a key or a mouse event holds `alt`, `ctrl` and
`shift` `true` when held. Each event is typed as the modes the session's program set encode it, so a
client need not know them: a paste between bracketed paste's markers while the
program asked for them, and under pixel reports (mode 1016) nothing of a mouse event without
pixels. An event `serve` does not read gets -32602, `each event names a key, or a mouse event's
action and button, with both of its pixels or neither`, and, to a `name@host` session, one whose
line to the host would pass 1 MiB, `each key event's line to the host takes at most 1048576
bytes`. `session/input` and `session/keys` type as `linger send`
does, at the session's keyboard, and are answered as a send exits: `done` where it exits 0, and else
-32803 with what it says, as `session 'NAME' ended: its program was given N of the M bytes sent`.
`session/resize` is answered `done` once the session's daemon took the size. Each waits as long as
its session takes, holding up no other session's, and one still waiting when its attach ends, as at
a detach, gets -32803, `no answer from the session`: its keys or size may or may not reach the
session. At most 64 of an attach wait; one more gets -32803 at once, saying that nothing was typed.
A `name@host` attach's controls go to its host's `serve`, and each is answered as the host answered
it, whichever the host answers first, or -32803, `no answer from linger serve on 'host'`, when
the host's `serve` gives none, or writes, while a control awaits it, a line that is neither a
JSON-RPC 2.0 response nor a notification, or a response to a request it was not asked, which ends
the attach or table as a lost connection does, `linger serve on the host answered out of turn`; but
a host's `serve` of a build before 398 answers keys `done`
whatever its session's daemon dropped, so a `session/input` it answered so is answered -32803,
`HOST runs build N of linger, whose serve does not tell what its session's daemon drops, so these
keys may or may not have reached the session; upgrade it`, and a `session/resize` as it answered.
A read-only attach refuses all three with -32001, `read-only: input refused`, and its session
receives nothing of them, as does any attach once its session ended. When the session ends, the last
update carries
`closed`, the result of the attach: the answer its ending gives, how the session ended as `ending`,
and what the attach said as `said`, as of the daemon's last message when that ended it, before the
line that says how the session ended, which `ending` gives. Every session `linger attach` reaches,
`session/attach` reaches as it does: a saved session is resumed and streams; an ended one whose
ending nobody saw streams the repaint of the screen its program left, then `closed` with how its
program ended, and stays saved, as an attach through `serve` discards nothing; a read-only attach
of a saved one shows its screen until the client detaches, and keeps it saved; and a `name@host`
session streams from its host's `session/attach`. A writable attach or table of a `name@host`
session whose host's `serve` is of a build before 335, which answers a control once it wrote it, is
refused, `HOST runs build N of linger, whose serve answers a key before its session's daemon takes
it; upgrade it, or attach read-only`; a read-only one opens as before. A client that stops reading
falls behind as an attached terminal does, and is never cut off:
`serve` stops reading the daemon while 64 KiB wait for the client, the daemon then drops the output
it owes the attach as it does a terminal's, and once the client reads again the stream carries a
repaint of the session as it then stands, then its output as it comes.

A client that draws a grid follows a session's terminal as serve-table 2's table, a protocol with
no text of its own: the statements of `Linger/App/CoreSpec/Screen.lean` and
`Linger/App/CoreSpec/Serve.lean` are its protocol. `session/table` (`name`, optional `readOnly`)
attaches to the session as `session/attach` does, writable unless `readOnly`, and reaches every
session it reaches, a `name@host` session through its host's `session/table`; it answers `done`,
and from then on `session/table/changed` brings the client's grid to the session's screen, the one
`session/screen` follows, with the `subscription`, the latest when the client reads late, never a
backlog; a table that a detach from elsewhere ends before it opened answers `notDone` instead.
Its params are serve-table 2's frame, whose members are, by key: `clipboard`, the writes
the session's program asked for (OSC 52) since the frame before,
`{"dropped":N,"writes":[[SELECTION,DATA],...]}`, the last 16, each `null` when too long to hold,
and how many came before them, never a read of the clipboard; `cursor`, `[Y,X,SHOWN]`; `history`,
what changed of the lines that left the top of the screen,
`{"back":N,"dropped":N,"erase":B,"length":N,"rows":[ROW,...]}`: a pane drops what it holds of
them when `erase` is true and else its `back` newest, then appends a gap for each of the `dropped`
and the `rows`, oldest first, at most 1000, and keeps the newest `length`, which the first frame,
the first after the table's connection to the session ends and the first after the program erased
them carry whole; `modes`, as the program set them, `appCursor` (DECCKM), `appKeypad` (DECKPAM),
`bracketedPaste` (2004), `cursorBlink`, `cursorShape` (0 to 6, as DECSCUSR sets it), `focus`
(1004), `mouse` (0, 9, 1000, 1002 or 1003), `mouseEncoding` (0, 1005, 1006, 1015 or 1016) and
`reverseVideo` (DECSCNM); `rows`, each row that changed, whole, `[[INDEX,ROW],...]`; `size`,
`[ROWS,COLS]`; `title`, its code points; and `version`, its number, 1 for the first. A row is its
runs of cells drawn in one pen, each `[PEN,[CELL,...]]`, a pen `[FG,BG,ATTRS]`, each colour
`null` for the pane's own, a palette index or `[R,G,B]`, and its attributes the sum of bold 1,
dim 2, italic 4, underline 8, reverse 16, strike 32 and blink 64, and a cell `[WIDTH,SCALAR,...]`,
1 wide, or 2 on a wide character's left half and 0, with no scalar, on its right half, its scalars
the code points of the character it draws and of its marks, as `capture` prints them. The frames
take a new size once the session's next output confirms it, as `session/screen`'s rows do. A table
goes on when its session's worker ends, as an attach does, and so do its looks at the session's
screen: once those lost the session, the table ends as an attach that lost it does, `refused`,
saying `connection lost for 'NAME'`, so that no table stays open on a screen nothing looks at. A
`name@host` table whose host sends a frame serve-table 2 does not admit, as a host whose `serve`
speaks serve-table 1 does, ends, saying `the host sent a frame serve-table 2 does not admit`.
`session/input`, `session/keys`, `session/resize` and `session/detach` work on a table as on an
attach, the first three answered as an attach's are: a table not answered yet refuses them with
-32602, `no such subscription`, and a read-only table, or one whose session ended, with -32001. When
the session ends, the last update carries the frame of the
last screen its program left, and `closed`, with how it ended and, as `said`, what the table's
request said, as `attach` says it.

## Panes

`linger serve-table NAME` serves a session's screen to a pane, a program that draws it, as
serve-table 2 on its standard input and output, one JSON-RPC 2.0 object a line, each in canonical
JSON. Its first line is the hello, which names the protocol and its version,
`{"jsonrpc":"2.0","method":"serve/hello","params":{"protocol":"serve-table","version":2}}`. It
opens the session's table on a `serve` of its own and writes each update as a frame,
`screen/changed`, the k-th numbered k, its params the frame's members as `session/table/changed`
carries them. The pane's `ui/input` types the UTF-8 of its `bytes` into the session, `ui/keys` its
`events`, each as `session/keys` carries it, and `ui/resize` gives the session its `rows` and
`cols`, each 1 to 1000, which the frames take once the session's next output confirms them.
`serve-table` reads the pane's lines once the table is open, so the size and keys a pane sends as
it starts reach the session, and hands each control to its `serve` as the table's `session/input`,
`session/keys` or `session/resize`; it answers the control by its id once `serve` answered that,
`{"version":N}`, N the number of the last frame written before the answer, 0 before the first, and
otherwise with `serve`'s error, so a success means what `serve`'s `done` does.
`--read-only` attaches read-only and refuses all three with -32001, `read-only: input refused`, the
error `serve` gives a read-only attach's input. A control's params read as `serve` reads a
method's: a member the control does not define is ignored, and a member missing or of another type
gets -32602, its `data` `serve`'s reason, such as `ui/resize: rows: expected a natural number,
found decimal 1.0`, as does a size outside 1 to 1000. A line that is no JSON text, one longer than
1 MiB or with a lone surrogate's escape among them, gets -32700 and one that is no request -32600,
each with id null, a method serve-table 2 does not have -32601, by its id, and a notification
nothing.
When the session ends, the last line is the frame of the screen its program left, even when it
ended as the table opened, its daemon closing the table's connection before it let the table in,
and nothing follows it; `serve-table` exits as `attach` does of that ending, saying on standard
error what `attach` says. When its standard input ends first, the table
lets the session go, which runs on, and it exits 0, as `serve` does; when the pane stops reading,
its standard output closed, it lets the session go at once and exits 1. It reaches every session
`attach` reaches: a saved one, which it resumes, or shows read-only and keeps saved; an ended one
whose ending nobody saw, whose final screen it shows before it exits with that ending, keeping it
saved; and a `name@host` session, through its host's `serve`.

## Upgrades

A command that must speak a session's wire, an attach in either mode, a rename and, at a session
with no keyboard, a send, first moves the session onto the linger that runs it, saying nothing, when
the session's daemon was built at an earlier step, as `ls --porcelain NAME` reports in `build`, or
reports no build, and can hand
its session over: the daemon's worker replaces its own image with that binary, keeping its process
and every connection, while the holder keeps the program and its terminal, so the program and
attached clients see nothing happen. `linger attach NAME`, read-only or not, `linger serve-table
NAME`, `linger rename` and `serve`'s `session/attach`, `session/table`, `session/screen`,
`session/history` and `session/rename` hand it to the linger that runs them, as such a send does,
and a command on a `name@host` session to the linger its host's `serve` runs. A daemon
that refuses keeps running, and the command says why on one line among what it says. `ls`, the
chooser, `capture`, `detach`, `resize`, `wait` and `kill` never hand a daemon over. A command that
must speak a session's wire takes the session over instead from a daemon an older linger started
that cannot hand it over: a daemon of this linger checks that the old one is the session's, this
user's, the parent of the session's program and the holder of its terminal, neither stopped nor
traced, stops it, takes its terminal, its socket and its locks, ends it with SIGKILL and serves the
session, whose program goes on as before. The screen starts as the old daemon last saved it, or
blank, up to that daemon's checkpoint interval old, until the program redraws or the terminal is
resized, and a client attached to the old daemon loses its connection. A takeover that fails
continues the daemon it stopped. A daemon whose wire this linger does not speak, as one it could not
take over, or one a newer linger started, is refused by every command that must speak its wire, exit
1, and by `serve`, in the same words: which linger started it, at which wire level, and to use that
linger or end the session with `linger kill NAME`. Its record's `reach` is `older` or `newer`, and
its row in `ls` says `(older linger)` or `(newer linger)`. A daemon this linger speaks to has
`reach` `this`, and one that a command would move first `handover`. A takeover needs Linux 5.6 or
later, with Yama's `ptrace_scope` at 0 where the kernel has Yama; on macOS it is unsupported, and
the command is refused.

Before a worker replaces its image, it asks that binary which forms of a session it reads, and on
anything but an answer within ten seconds that names its own it keeps running and says why. The
session serves on meanwhile. The worker then gives the holder the session whole and replaces its
image, which takes the session back from the holder. An upgrade writes no file of its own, and waits
for a write of the session's under way, since a disk that holds one up would hold the replacing up;
the session serves on until then. It goes between any two bytes the program writes, but while a
client's repaint waits for the program to end a string, when the worker keeps running and says so. A
binary that ends before it served costs the connections alone, since the holder then starts a worker
of the binary before it. The binary answers in a process group of its own, and its answer is
complete only once it has ended and nothing it left in that group still holds its output open; one
that has not answered within the ten seconds is killed with its group. A linger that predates the
question never gives such an answer, so no session moves onto one. A command gives a daemon that
said what it is a minute to answer the handover, and a takeover a minute, so a daemon a loaded host
slows still moves; one that does not answer in time keeps running, and the command says why. The
holder stays what it was, and a newer linger's takes over once the session is started again, as
after a shutdown; until then a session that builds 607 to 609 started has no keyboard: an attach to
it that is not read-only exits 1, saying so, as a send does. A daemon of build 606 or earlier is one
process, which hands its session over by its own means and becomes the holder.

## Names

`linger rename old new` gives a session a new name; its program, terminal, clients, waiters and
status stay as they were, and so does `LINGER_SESSION`, which holds the session's ID, fixed when
the session was created. A new session's ID is its name; a name whose ID a renamed session still
holds gets a fresh one. `rename` refuses a name a live or saved session has, an ended one `ls`
still lists included, and a session whose daemon this linger does not speak to, once it moved one
an earlier build started onto this linger (see Upgrades). A name whose session's ending was seen
it takes as a start does, and the final screen that session left goes. `rename` waits for the
session's daemon to say what it is, as every command does, and up to 10 s for another rename to let
the names go, and refuses, changing nothing, when that takes longer. It asks the daemon before it
takes the names, so that a rename that waits on a daemon holds up no other.

A command that starts nothing says why and, once it answers, leaves nothing of its request: a new
session's name, files and daemon's log go, and a saved session stays as it was. Of a daemon that
ended, or did not answer, without saying why, it quotes the last line of that daemon's log, each
control as a visible mark, since nothing keeps the log. When the command could not hear how its
request ended, as when it gave up waiting or was killed, the daemon keeps that ending: its log
says it, and `wait` tells a failure's status. A listing of every session removes the name of a
session that is not there, as a start that crashed before its first writes leaves one, with every
file of its ID.

A name holds no control character and no bidirectional control (U+061C, U+200E, U+200F, U+202A to
U+202E and U+2066 to U+2069), which would reorder the text after it. The next command renames a
session an older linger named with one to its name with `_` for each, or, when another session
has that name, to the first of its `-2`, `-3`, … that none has.

## tmux-resurrect saves

linger reads the latest tmux-resurrect save where tmux-resurrect keeps it, and never writes,
moves or deletes anything there. `linger ls` and the chooser list each of its panes as `~`,
`(saved by tmux)`, after your saved sessions, while linger has no session, checkpoint or ending
under the pane's name; `linger ls --porcelain` gives those rows the field `source`, `tmux`.
`linger attach NAME`, or `linger resume NAME`, starts a fresh shell in the pane's directory on
its saved screen, with its saved command at the prompt, as any resume does; a name that is already a
session's stays that session's. `linger wait NAME` and `linger capture NAME` of a pane exit 127, saying that the
save has a pane of that name, which `linger resume NAME` runs. `linger kill NAME` hides the pane
for good, recording the ending a kill leaves.
`linger ls --resurrect` writes your sessions' names and directories as a save, to standard output
only. It waits up to 10 s for the daemons of your live sessions to answer, all of them together,
and refuses, writing nothing, when one has not answered by then.

## Remote hosts

Every command takes a `name@host` target, and `linger ls -r` and the chooser also list the
sessions of the hosts in `~/.config/linger/remotes`. Each line names a host, then the command
that runs linger there, as you would type it before `linger`. A line that is only a host reaches
it with `ssh -T`:

```
devbox
box   docker exec -i box
pod   kubectl exec -i pod --
```

Blanks separate words, which are never quoted or expanded. A line whose first word starts with
`#` is a comment. Every command on a remote session runs `linger serve` on its host through its
command and calls the method of its request there, as any client of `serve` does, with every
argument in JSON, so no shell reads any of them: what the command finds, shows and says is what the
host's linger answered, each line it said prefixed with the host. A command waits up to 5 minutes
for each answer it awaits of the host, the handshake's among them, but `wait`'s and `kill`'s, which
come as their session ends, and those of an attach and a table, which you leave with the detach key.
Past that, linger takes the link as lost: it ends the command's transport, with SIGTERM first when the
transport shares the terminal, says each line the transport wrote on standard error, prefixed with
the host, then `no answer from linger serve on 'HOST' within 300 s, so linger ended its transport:
it changed nothing there`, or `it cannot tell what was done there` once it wrote some of a request
that changes something, and exits 124. While a command waits for its answer, a host of build 587 or
later writes every 30 s that it still works on it, and at the first such notice the command says
what it waits for, but for a `wait`, whose name says it, and a `send -`. A `wait` or a `kill` that
hears nothing from the host for 5 minutes takes the link as lost in the
same way: it ends the transport, says each line the transport wrote on standard error, prefixed with
the host, then `linger serve on 'HOST' wrote nothing for 300 s, so linger ended its transport: it
changed nothing there`, or, for a kill, `it cannot tell what was done there`, and exits 124; on a
build before 587, which writes no such notice, both wait for the answer alone. A host
of a build before 396
answers a send `done` whatever its session's daemon dropped, so a send there that the host
answered 0 or 1 exits 125, saying `HOST runs build N of linger, whose send does not tell what its
session's daemon drops, so what was sent may or may not have reached the session; upgrade it`.
An attach is linger's own attach client, conversing with the host's `session/attach`: the detach
key, the title, the synchronized repaint and the handback are the same as for a local session,
and the far end needs no terminal. It sends its keys and its size to a host of build 335 or later
as notifications, which await no answer, so that none is refused while the session's daemon has
yet to confirm those before it, and to an older host as requests, which its `serve` answers once
it wrote them. Both wait until the host let the attach in: what you typed by then goes first, in
order, and then the size. `ls -r` calls
`sessions/list` of each host and lists the records it returns, each named `name@host`, and exits 1
when a host lists nothing, which has no row: of a host that does not answer within 3 s it says each
line the host's command wrote on standard error, prefixed with the host, then `no answer from
linger serve on 'HOST'`, and a host whose linger does not speak `serve` it refuses, `HOST runs a
linger without serve; install a current linger there`. The chooser shows what the other hosts
listed. Linger reads each line a host's `serve` writes as any JSON text, as `serve` reads a
request, and as a JSON-RPC 2.0 message, a request's answer the first response to it and an update a
notification, and every host since build 242 writes it so; it refuses one whose welcome it does
not read, as another build's, one from before `serverInfo` held `build` among them, `HOST runs
another build of linger, whose serve's welcome this one does not read; run the same build on
both`. A command on `name@host` gives the
host's `serve` its starter's name as `clientInfo`, so a session it starts there records the same
`started_by` a start here would: `cli`, or the name a client of this linger's `serve` gave. The
chooser lists remote hosts when it opens and when you press Ctrl-L, which also redraws the screen,
and its header says how long ago it listed them, as `remote 12s`. A session whose daemon does not
answer one of the chooser's listings in time keeps the row it showed, with its mark and its place,
until its daemon answers.
