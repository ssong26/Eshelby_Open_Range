# The strong Eshelby conjecture for eigenstresses with two equal principal values: estimates in the open range

Siyuan Song. Paper: [`paper/Eshelby_Open_Range.pdf`](paper/Eshelby_Open_Range.pdf), source [`paper/Eshelby_Open_Range.tex`](paper/Eshelby_Open_Range.tex).
Problem: [Physics Commons PC-90197](https://openrsi.foundation/openrsi-physics/commons/p/PC-090197/). Earlier part, c ≤ -1 or c ≥ 1/2: [Eshelby_Conjecture](https://github.com/ssong26/Eshelby_Conjecture), [doi:10.5281/zenodo.25554554](https://doi.org/10.5281/zenodo.25554554).

## Result

Let Ω be a bounded connected open inclusion in an infinite homogeneous isotropic elastic solid (μ > 0, -1 < ν < 1/2) with uniform eigenstress diag(k₁, k₁, k₃), k₁ ≠ k₃. Suppose the induced strain is uniform in Ω. Put

$$c = \frac{k_1(1-2\nu)}{k_3-k_1}, \qquad \Lambda = \frac{\operatorname{diam}\Omega}{|\Omega|^{1/3}}.$$

No symmetry of Ω is assumed.

1. **Gap estimate, -1 < c < 1/2.** If E is the smallest ellipsoid enclosing Ω, then |E∖Ω|/|Ω| is at most C₁ Λ¹² (2(1+c)/3)^(5/2) and at most C₂ Λ^(33/2) ((1-2c)/3)², with explicit C₁ and C₂.
2. **Isolation, c < 0.** There is κ(c) > 0 such that a Lipschitz Ω that differs from some ellipsoid E by a volume of at most κ(c) A⁻¹⁸ |E|, A = diam E/|E|^(1/3), is an ellipsoid.
3. **Beyond c = -1.** There is an absolute constant ε₀ > 0 such that a Lipschitz Ω with -1 < c < -1 + ε₀ Λ⁻¹² is an ellipsoid.
4. **Focal criterion, c < 0.** If the closure of a Lipschitz Ω contains the focal set of its matched ellipsoid E, then Ω = E.

The conjecture that Ω must be an ellipsoid remains open for -1 < c < 1/2. The constants κ and ε₀ are not computed.

## Contents

| Path | Content |
|---|---|
| `paper/` | the paper |
| `lean/` | Lean 4 proofs of Theorems 1.1 to 1.4 and Lemma 5.1; see [`lean/README.md`](lean/README.md) for the exact scope |
| `checks/` | floating-point checks of some ingredients, not part of the proofs |
| `log.md` | work log with times, including attempts that failed |

## Reproduce

    pip install -r requirements.txt
    python checks/check_open_range.py      # a few seconds
    bash lean/check.sh /path/to/LeanSolid  # see lean/README.md

## AI use and review status

The mathematics was found by Claude Opus 5.6 (Anthropic), which also searched the literature, wrote the numerical checks and the new Lean proofs, and drafted the manuscript. Separate sessions of the same model reviewed the manuscript. GPT-6.3 Astra Light (OpenAI), used through Codex, tested an earlier version. Gemini Neon (Google) read the Lean source files and the manuscript and reported no error; it did not compile the files. The author chose the problem and the direction of the work, compared the Lean statements with the theorems with the help of Codex and Gemini, read the manuscript for its overall logic and for the accuracy of its claims, and stress-tested the results. The author did not check the symbolic calculations in detail, and the Lean proofs were not read line by line. The full statement is in the paper. The paper has not been peer reviewed.

## Licence

Code (`lean/`, `checks/`, workflow): Apache-2.0, see [`LICENSE`](LICENSE). Paper, outputs and log: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
