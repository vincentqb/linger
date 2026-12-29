# linger

Terminal sessions that outlive the terminal, for Linux and macOS, in Lean 4. What linger guarantees
is stated in `Challenge.lean` and judged by Lean Software Challenge \cite{lsc}.

## Build

Install elan and clang (on Linux also binutils `ar`), then:

```sh
./lake build
ln -sf "$PWD/.lake/build/bin/linger" ~/.local/bin/linger
```

## Use

```sh
linger attach work
```

Ctrl-\ detaches, and the same command attaches again. `linger --help` lists the rest; `recipes/`
holds settings for terminals, prompts and ssh.
