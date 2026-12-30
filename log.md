# Work log

Times are UTC. The log was put together on 30 December 2026 from the session records and file dates. Unless stated otherwise the work was done by Claude Opus 5.6. "Author" is Siyuan Song. The full session records are kept privately.

Notation: c = k1(1-2ν)/(k3-k1). The range c ≤ -1 or c ≥ 1/2 was settled in [Eshelby_Conjecture](https://github.com/ssong26/Eshelby_Conjecture).

## 21 to 22 December 2026: energy method for c < 0
- Energy argument for c < 0: an inclusion with uniform strain whose matched ellipsoid has its focal ellipse inside the inclusion is an ellipsoid (first form of Theorem 1.4). Local rigidity near every ellipsoid by compactness.
- Rigidity slightly beyond c = -1 for bounded aspect ratio, by compactness, without a rate, for domains with C^{1,α} boundary.
- Failed: removing the focal condition. The inequality ∫_E Θ_Ω ≥ 0 was not proved for general inclusions.
- Separate Claude sessions reviewed these results.

## 28 December 2026, 19:17 to 21:20: attempts on the whole range, not successful
- The author relayed messages between this work and a parallel exploration with Gemini. Gemini checked the focal lemma and found no error. No result of that exploration is used in the paper.
- Pointwise comparison of two harmonic functions outside the inclusion, under mirror symmetry (condition "A"). No proof. The stronger conjecture, that the ratio has its maximum on the surface, was refuted numerically by a thick-walled cylinder with a cavity and two small openings, and then, with an added convexity condition in the x3 direction, by a plate with connected holes.
- Continuation in c from c = -1. Dropped: a one-parameter family of surfaces cannot keep both interior conditions.
- A surface inequality from uniform dilation. It fails for S-shaped and deep C-shaped test bodies.
- A sign rule for third moments. It held on 36 shapes and was then refuted by shapes tuned to have vanishing third moment.

## 29 December 2026, 00:42 to 01:18: gap estimate
- 00:42 to 01:06: reduction to the middle section and the convex case. Not completed.
- 01:10: gap between the inclusion and its smallest enclosing ellipsoid bounded by a power 3/2 of the distance of c from either endpoint (first form of Theorem 1.1).
- 01:18: a separate Claude session found no error and improved the exponents to 5/2 (c → -1) and 2 (c → 1/2).

## 30 December 2026: paper and Lean
- 05:10: the author asked for a complete write-up. Literature search: Physics Commons #2398 already contains the results near ellipsoids for 0 ≤ c < 1/2, which were therefore removed from the claims.
- 05:24, draft 1: quantitative isolation in volume for Lipschitz domains (Theorem 1.2, exponent 57/2) and an explicit range beyond c = -1 (Theorem 1.3, exponent 81/5).
- 05:35, review by a separate Claude session: no mathematical error. Two statements about earlier work had to be corrected (#2021 announces local rigidity for all c < 0; the sign lemma is earlier and stronger in the dawn-yearn notes). Better coordinates proposed.
- 05:40, draft 2: exponents 20 and 64/5. Changes reviewed again, no error.
- 07:21: report of an adversarial test of draft 2 by GPT-6.3 Astra Light in Codex, run by the author. No counterexample and no error in the theorems. It proposed a more elementary proof of Lemma 2.1 and the weaker hypothesis in Theorem 1.4. Its statement that the old proof of Lemma 2.1 had a gap was mistaken: the integrals converge, only the reason had not been written down.
- 07:24, draft 3: exponents 18 and 12. Reviewed, no error.
- 07:24 to 09:20, Lean: Theorem 1.1 at 07:39, Lemma 4.1 at 08:03, Theorems 1.2 and 1.3 at 08:54, then Lemma 5.1 and Theorem 1.4 by 09:12. Shorter proofs of Lemmas 4.1 and 5.3 were found on the way.
- 13:01 and 13:04: the author, with Codex and Gemini Neon, compared the Lean statements with the paper item by item. No mismatch. Requests for full definitions led to `Read.lean`.
- 13:16, draft 4: shorter, with the proofs taken over from Lean. The four theorems are unchanged. 13:18: new proofs reviewed by a separate Claude session, no error; it also compiled all 66 files itself on another machine.
- 13:22: the author confirmed what they had checked (see the statement in the paper).
- 13:48: Gemini Neon read the Lean sources and draft 4 and reported no error. It did not compile.
- After 13:49: this repository was assembled. All 66 files were compiled again from this folder into an empty one (`lean/check_output.txt`). The only change to the paper is the sentence in Section 8 that links to this repository.
