<p align="center"><img src="assets/banner.png" alt="WOWII Conjecture 402: the smallest counterexample has 11 vertices" width="100%"></p>

<p align="center">
  <img src="https://img.shields.io/badge/Lean-v4.35.0--rc2-2ec4b6" alt="Lean v4.35.0-rc2">
  <img src="https://img.shields.io/badge/sorry-0-2ec4b6" alt="0 sorry">
  <img src="https://img.shields.io/badge/axioms-propext%20%C2%B7%20choice%20%C2%B7%20Quot.sound-9b5de5" alt="standard axioms only">
  <img src="https://img.shields.io/badge/native__decide-none-9b5de5" alt="no native_decide">
  <img src="https://img.shields.io/badge/license-Apache--2.0-8a93a6" alt="Apache-2.0">
  <a href="https://doi.org/10.5281/zenodo.25297662"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25297662.svg" alt="DOI"></a>
  <a href="https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000069"><img src="https://data.palomar-registry.org/badges/PALOMAR-2026-12-14-000069.svg" alt="Palomar registration"></a>
</p>

# WOWII Conjecture 402: the smallest counterexample has 11 vertices

Conjecture 402 of *Written on the Wall II* (Graffiti.pc) claims that every connected graph `G` on
`n > 2` vertices satisfies

    γ₂(G) ≤ 2 · (isolates(G[A_δ]) + |{v : |N(v) ∩ A_Δ| = 1}| + γₜ(G)),

where γ₂ is the 2-domination number, γₜ the total domination number, and A_δ, A_Δ the vertices of
minimum and maximum degree.

## Citation

The software is archived on Zenodo. Cite this version:

> Ivan Chupryna. (2026). *A Kernel-Checked Minimality Proof for the Smallest Counterexample to WOWII Conjecture 402* (Version 1.0.0) [Computer software]. Zenodo. https://doi.org/10.5281/zenodo.25297663

- Version DOI: [10.5281/zenodo.25297663](https://doi.org/10.5281/zenodo.25297663)
- Concept DOI (all versions): [10.5281/zenodo.25297662](https://doi.org/10.5281/zenodo.25297662)

## What is proved

`Wowii402.conjecture402_minimal_order` (`Challenge.lean`, proved in `Solution.lean`):

* the inequality holds for every connected graph on 3 to 10 vertices;
* it fails for a connected graph on 11 vertices.

The inequality is verbatim the one in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/4b7f4eea89c40e7bcb940da6d0e40c176664767d/FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean).
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. There is no
`native_decide`: every certificate is checked by the Lean kernel.

![The 11-vertex counterexample: total domination number 2, 2-domination number 5](assets/g11.png)

## Prior work

The conjecture was disproved before this project:
[formal-conjectures issue #10209](https://github.com/google-deepmind/formal-conjectures/issues/10209)
gives the 11-vertex counterexample used here (`Wowii/Minimal.lean`) and reports a computer search
through 10 vertices, and K. Basmacı ([doi:10.5281/zenodo.25019831](https://doi.org/10.5281/zenodo.25019831))
gives a larger counterexample family. This project formalizes the counterexample from #10209 and
adds a proof, checked in the Lean kernel, that no counterexample has at most 10 vertices; that
search was previously reported only as an unverified computation. We searched formal-conjectures,
Zenodo, arXiv and the web and found no earlier formal proof of this bound, but we cannot rule one
out, so priority is unknown.

## Method

![Proof pipeline: graph, CNF formulas, CaDiCaL, LRAT certificates, RUP checker in the Lean kernel](assets/method.png)

The graphs are not enumerated. "There is a counterexample on n vertices" is written as a CNF
formula over edge variables.

1. A counterexample needs γ₂ > 2(i + m + γₜ) and n ≤ 10, so t + i + m ≤ 4 with t = γₜ.
2. No lower bound on γₜ is needed: it suffices to require a total dominating set of size t and
   no 2-dominating set of size 2(t + i + m).
3. Symmetry breaking: the total dominating set comes first, and the adjacency matrix is
   lexicographically minimal under transpositions of neighbouring vertices.
4. The resulting 30 formulas (n = 5..10) are unsatisfiable. CaDiCaL produces LRAT proofs, and a
   reverse-unit-propagation checker, proved sound in Lean, re-checks them in the kernel.

| n | formulas | certificate steps |
|---|---|---|
| 5 | 1 | 13 |
| 6 | 1 | 161 |
| 7 | 4 | 566 |
| 8 | 4 | 1 967 |
| 9 | 10 | 7 804 |
| 10 | 10 | 26 155 |
| **total** | **30** | **36 666** |

Only one direction of the encoding is proved (every counterexample gives a satisfying
assignment), so the completeness of the encoding needs no review. Connectivity is used only to
get a total dominating set.

## Files

* `Challenge.lean` — the statement, with the definitions copied verbatim from formal-conjectures.
* `Solution.lean` — the same theorem, proved.
* `Wowii/Defs.lean` — the copied definitions.
* `Wowii/Rup.lean` — the RUP checker and its soundness proof (independent of graphs).
* `Wowii/Encode.lean` — the formulas.
* `Wowii/Sound.lean` — every such graph gives a satisfying assignment.
* `Wowii/Certs.lean` — loads `certs/` and lets the kernel check them.
* `Wowii/Main.lean` — from an arbitrary graph to a relabelled graph on `Fin n`.
* `Wowii/Minimal.lean` — the 11-vertex counterexample and the combined theorem.

`gen_certs.py` and the meta code in `Certs.lean` only produce data and need not be trusted.

## Build

    lake exe cache get
    lake build

On a 2-core machine, checking the certificates (`Wowii.Certs`) takes about 11 minutes and the whole
build about 17 minutes. `lake env leanchecker Wowii.Certs` takes about 9 minutes; run
`leanchecker` on one module at a time, since all modules together need more than 7 GB of memory.

## Regenerating the certificates

    lake build export && ./.lake/build/bin/export && python3 gen_certs.py

Lake does not track `certs/`; after regenerating, delete `.lake/build/lib/lean/Wowii/Certs.*`.

## Limitations

This is not a library for an arbitrary decidable property. A new property needs its own encoding
and soundness lemma; `Rup.lean` and the symmetry breaking carry over.

## Author

Ivan Chupryna. The author's own scripts, including an ML-based method of his own, automated data
processing and enumeration. Claude
(Anthropic) helped review the proof, port it to Lean v4.35.0-rc2 and write the documentation.
