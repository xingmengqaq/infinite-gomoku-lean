# A Lean proof that Black wins infinite-plane Gomoku

From the empty integer lattice `ℤ × ℤ`, Black has a strategy that completes five in a row in finitely many moves against every legal White response. Black moves first. Each player places one stone on an empty point per turn. Five consecutive stones horizontally, vertically, or along either diagonal win immediately. Overlines count, and both players have unrestricted moves.

在无限整数棋盘上，双方从空盘轮流落一子，黑先，无禁手，长连算胜。无论白棋如何合法应对，黑棋都能在有限步内先成五。[主定理](lean/Gomoku.lean) · [棋规与必胜策略的定义](lean/Gomoku/Game.lean)

```lean
import Gomoku

#check Gomoku.blackWins  -- Gomoku.blackWins : Gomoku.EmptyBlackWin
```

## Build and audit

The project uses Lean 4.36.0 and its standard library. A checkout contains every input read by the proof. From the repository root, run the following with Lean and Lake installed. The Python helper limits the number of certificate batches built simultaneously and finishes by running `lake build`.

```sh
cd lean
python3 tools/build.py --jobs 4
lake env lean tools/Audit.lean
```

On Windows, `python tools/build.py --jobs 4` runs the same helper. Lake can also build the project directly with `lake build` from the `lean` directory.

The audit checks the statement against an empty board with Black to move and inspects its transitive axioms. The verified theorem uses `propext`, `Classical.choice`, `Quot.sound`, and 240 closed Boolean computations checked with `decide +native`. Those computations trust Lean's native compiler. The audit prints their names and checks that every such axiom asserts that a Boolean expression equals `true`. [Audit source](lean/tools/Audit.lean)

## How the proof covers the plane

Black opens at the origin. The archived opening classification singles out 24 first moves by White, represented up to rotation and reflection by `(1,0)`, `(1,1)`, `(2,0)`, `(2,1)`, and `(3,0)`. Lean matches the two lists of cells and verifies the winning continuations for these five cases. [Opening symmetries](lean/Gomoku/First.lean) · [Archived coordinates](lean/Gomoku/Archive.lean)

For every other opening reply, the proof combines local strategy certificates with lemmas for arbitrarily distant White moves. For replies grouped together in a certificate, the replay keeps track of their possible locations and checks whether White could complete five first. The finite part uses 1,337 distinct four- or five-stone starting positions in 112 batches. The theorem `outside24` and the five central cases together cover every legal first White move. [Certificate replay](lean/Gomoku/Replay.lean) · [Distant moves](lean/Gomoku/Far.lean) · [Opening coverage](lean/Gomoku/Completion.lean) · [Verified batches](lean/Gomoku/Leaves.lean)

The main theorem proves eventual victory. The historical opening table also reports a bound of Black's 28th move for first White moves outside the central 24. That numerical bound belongs to the earlier opening analysis. [Historical table](results/five_search_20261122/round_0005/first-move-bound-except-24.json)

## Problem history

József Beck posed the unrestricted infinite-board game as Open Problem 4.1 in *Combinatorial Games: Tic-Tac-Toe Theory* (2008, p. 60). Allis, van den Herik and Huntjens had previously solved the 15 × 15 game. Czifra, Csóka, Zombori and Makay explain why the finite result implies a Maker–Breaker win on the plane while leaving open the game in which White can also win by making five first. [Beck, Open Problem 4.1](https://www.cs.umd.edu/users/gasarch/COURSES/752/S26/BOOKS/Combgamesttt.pdf#page=75) · [Allis et al. (1993)](https://cdn.aaai.org/Symposia/Fall/1993/FS-93-02/FS93-02-001.pdf) · [Czifra et al. (2021), p. 2, footnote 2](https://arxiv.org/pdf/2107.05363#page=2)
