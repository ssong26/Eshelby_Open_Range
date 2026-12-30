# Lean 4 proofs of Theorems 1.1 to 1.4 and Lemma 5.1

Lean 4.36.0, Mathlib v4.36.0, [LeanSolid](https://github.com/AI4Solid/LeanSolid) at commit `004f152d90463b6fc9932b7edadf3b8eefdae588`. All results start from the weak equation of elastostatics and have no unproved hypothesis. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1, gap estimate, with its constants | `WholeV4.gap_estimate` | `GapMain.lean` |
| Theorem 1.2, isolation of ellipsoids, c < 0 | `WholeV4.isolation` | `Past.lean` |
| Theorem 1.3, beyond c = -1 | `WholeV4.beyond` | `Past.lean` |
| Theorem 1.4, focal criterion, c < 0 | `WholeV4.focal_criterion` | `MFin.lean` |
| Lemma 5.1, the matched ellipsoid exists and is unique | `WholeV4.matched_ellipsoid` | `MFin.lean` |

`Read.lean` gives readable forms of the definitions: the focal set is the solid ellipse described in the paper (`OpenRange.focal_eq`), the operator T is an explicit integral (`OpenRange.TT_explicit`), and the potential Θ_E of a matched ellipsoid is nonnegative in the whole space (`OpenRange.IsMatched.nonneg`). `Main.lean` prints all statements and the axioms they use.

## Scope

**Not proved in Lean:** uniqueness of the ellipsoid of least volume. Theorem 1.1 is proved for every such ellipsoid, and one is proved to exist.

**Integrability:** the paper assumes u ∈ L⁶, which implies that u is locally integrable. Lean does not ask for it, and the theorems cover the solution of the paper. For a u that is not locally integrable, Lean's integral is 0 by convention and the weak equation has no physical meaning. No claim is made for that case.

**Where the Lean proof differs from the paper:** the positivity of the interior quadratic form (no Fourier transform), and existence and uniqueness in Lemma 5.1. The rest broadly follows the paper, so it checks the argument of the paper and is not a second, independent proof.

## Files

| Files | Content |
|---|---|
| `base/` | the 22 files of [Eshelby_Conjecture](https://github.com/ssong26/Eshelby_Conjecture) v1.0.2, unchanged |
| `Cone` `GapCore` `GapField` `Shape` `GapFinal` `GapMain` | Theorem 1.1 |
| `Scale` `Zyg` `Growth` `Grad` `Limit` `Blow` `Sign` `MaxP` | Lemma 4.1 |
| `Newton` `Pot` `Link` `Theta` `Energy` | weak equations of the potentials, subharmonicity, positive energy |
| `Rot` `Plane` `Ell` `Conf` `Aff` `Focal` | potentials of ellipsoids, confocal comparison, focal criterion for a given matched ellipsoid |
| `Nondeg` `Hold` `Fill` `Step` `Match` `Crit` `Near` `Close` `Norm` `Weak` `Iso` `Past` | Theorems 1.2 and 1.3 |
| `Layer` `PosA` `MExist` `MUniq` `MFin` | Lemma 5.1 and Theorem 1.4 |
| `Read` | readable forms of three definitions |
| `Main` | prints the statements and their axioms |

## Check

With Git and elan installed, from this folder:

```bash
git clone https://github.com/AI4Solid/LeanSolid.git /tmp/LeanSolid
(cd /tmp/LeanSolid && git checkout --detach 004f152d90463b6fc9932b7edadf3b8eefdae588 \
  && lake exe cache get && lake build LeanSolid)
bash check.sh /tmp/LeanSolid
```

`check.sh` compiles the 66 files into a new empty folder; the 8 main statements must report the three axioms above. This takes about 6 minutes on 4 cores, after LeanSolid is built. `check_output.txt` is the output of the run of 30 December 2026 on this folder.

## Who wrote and who checked

The files in `base/` were written with GPT-6.3 Astra Light and Gemini Neon (medium), see their repository. The other 44 files were written by Claude Opus 5.6. The author, assisted by Codex and by Gemini Neon, compared the Lean statements with the theorems of the paper item by item. The proofs were checked by Lean and not read line by line by the author. Gemini Neon read the source files and reported no error; it did not compile them.
