import MFin

/-! Readable forms of three definitions: the focal set is the solid focal ellipse, the operator `T` is an explicit
    integral, and `Θ_E ≥ 0` in the notation of Lemma 5.1. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal
noncomputable section
namespace OpenRange
open Pole (R conv Density)

theorem inv_axes {G : Mat} {U : Mat} {l : V} (hU : Uᵀ * U = 1) (hG : G = U * diagonal l * Uᵀ) {s : ℝ}
    (h : ∀ j, 0 < l j - s) :
    G - s • (1:Mat) = U * diagonal (fun j => l j - s) * Uᵀ ∧
    (G - s • (1:Mat))⁻¹ = U * diagonal (fun j => (l j - s)⁻¹) * Uᵀ := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have e1 : G - s • (1:Mat) = U * diagonal (fun j => l j - s) * Uᵀ := by
    have : (diagonal (fun j => l j - s) : Mat) = diagonal l - s • 1 := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU', ← hG]
  refine ⟨e1, inv_eq_right_inv ?_⟩
  rw [e1]
  calc U * diagonal (fun j => l j - s) * Uᵀ * (U * diagonal (fun j => (l j - s)⁻¹) * Uᵀ)
      = U * (diagonal (fun j => l j - s) * (Uᵀ * U) * diagonal (fun j => (l j - s)⁻¹)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hU, mul_one, diagonal_mul_diagonal]
        have : (diagonal fun j => (l j - s) * (l j - s)⁻¹ : Mat) = 1 := by
          rw [← diagonal_one]; congr 1; ext j; exact mul_inv_cancel₀ (h j).ne'
        rw [this, mul_one, hU']

/-- **The focal set.** `G = U diag(a₁²,a₂²,a₃²) Uᵀ` with `U` orthogonal and `a₁² ≥ a₂² ≥ a₃² > 0`. In principal
    coordinates `z = Uᵀ(x-x₀)` the focal set is the solid ellipse with semi-axes `√(a₁²-a₃²)`, `√(a₂²-a₃²)` in the
    plane `z₃ = 0` (a segment or a point if some of the axes are equal). -/
theorem focal_eq {G U : Mat} {l : V} (x0 : V) (hU : Uᵀ * U = 1) (hG : G = U * diagonal l * Uᵀ)
    (h01 : l 1 ≤ l 0) (h12 : l 2 ≤ l 1) (h2 : 0 < l 2) :
    focal x0 G = {x | ∃ p q : ℝ, p^2 + q^2 ≤ 1 ∧
      Uᵀ *ᵥ (x - x0) = ![Real.sqrt (l 0 - l 2) * p, Real.sqrt (l 1 - l 2) * q, 0]} := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hl : ∀ j, l 2 ≤ l j := by intro j; fin_cases j <;> simp <;> linarith
  have hUU : ∀ v, Uᵀ *ᵥ (U *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hU, one_mulVec]
  have hpd : ∀ s, (G - s • (1:Mat)).PosDef ↔ s < l 2 := by
    intro s
    constructor
    · intro hs
      have hv : U *ᵥ (Pi.single 2 1 : V) ≠ 0 := by
        intro h
        have h3 := hUU (Pi.single 2 1); rw [h, mulVec_zero] at h3
        have := congrFun h3 2; simp at this
      have h3 := hs.dotProduct_mulVec_pos hv
      have e1 : G - s • (1:Mat) = U * diagonal (fun j => l j - s) * Uᵀ := by
        have : (diagonal (fun j => l j - s) : Mat) = diagonal l - s • 1 := by
          rw [smul_one_eq_diagonal, diagonal_sub]
        rw [this, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU', ← hG]
      rw [star_trivial, e1, U_dot, hUU] at h3
      simp [Pi.single_apply] at h3
      linarith
    · intro hs
      have hp : ∀ j, 0 < l j - s := fun j => by linarith [hl j]
      rw [(inv_axes hU hG hp).1]
      refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
      · change (U * diagonal (fun j => l j - s) * Uᵀ)ᴴ = _
        simp [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      · rw [star_trivial, U_dot]
        have hne : Uᵀ *ᵥ x ≠ 0 := by
          intro h
          apply hx
          have := congrArg (U *ᵥ ·) h
          simpa [mulVec_mulVec, hU'] using this
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
          ⟨j, Finset.mem_univ _, mul_pos (hp j) (sq_pos_of_ne_zero hj)⟩
  have hform : ∀ s, s < l 2 → ∀ x : V, (x - x0) ⬝ᵥ ((G - s • (1 : Mat))⁻¹ *ᵥ (x - x0)) =
      ((Uᵀ *ᵥ (x-x0)) 0)^2/(l 0 - s) + ((Uᵀ *ᵥ (x-x0)) 1)^2/(l 1 - s) + ((Uᵀ *ᵥ (x-x0)) 2)^2/(l 2 - s) := by
    intro s hs x
    rw [(inv_axes hU hG (s := s) fun j => by linarith [hl j]).2, U_dot, Fin.sum_univ_three]
    ring
  ext x
  set z := Uᵀ *ᵥ (x - x0) with hz
  constructor
  · intro hx
    have hx' : ∀ s, s < l 2 → (z 0)^2/(l 0 - s) + (z 1)^2/(l 1 - s) + (z 2)^2/(l 2 - s) ≤ 1 := fun s hs => by
      rw [← hform s hs x]; exact hx s ((hpd s).mpr hs)
    -- the bound for the partial sums, cleared of denominators
    have one : ∀ j, ∀ s, s < l 2 → (z j)^2 ≤ l j - s := by
      intro j s hs
      have h3 := hx' s hs
      have p0 : 0 < l 0 - s := by linarith
      have p1 : 0 < l 1 - s := by linarith
      have p2 : 0 < l 2 - s := by linarith
      have q0 : 0 ≤ (z 0)^2/(l 0 - s) := by positivity
      have q1 : 0 ≤ (z 1)^2/(l 1 - s) := by positivity
      have q2 : 0 ≤ (z 2)^2/(l 2 - s) := by positivity
      fin_cases j
      · exact (div_le_one p0).mp (show (z 0)^2/(l 0 - s) ≤ 1 by linarith)
      · exact (div_le_one p1).mp (show (z 1)^2/(l 1 - s) ≤ 1 by linarith)
      · exact (div_le_one p2).mp (show (z 2)^2/(l 2 - s) ≤ 1 by linarith)
    have lim : ∀ j, (z j)^2 ≤ l j - l 2 := by
      intro j
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := one j (l 2 - ε) (by linarith)
      linarith
    have z2 : z 2 = 0 := by have := lim 2; rw [sub_self] at this; nlinarith [sq_nonneg (z 2)]
    have two : (z 0)^2*(l 1 - l 2) + (z 1)^2*(l 0 - l 2) ≤ (l 0 - l 2)*(l 1 - l 2) := by
      have hf : ∀ ε, 0 < ε → (z 0)^2*(l 1 - (l 2 - ε)) + (z 1)^2*(l 0 - (l 2 - ε)) ≤ (l 0 - (l 2 - ε))*(l 1 - (l 2 - ε)) := by
        intro ε hε
        have h3 := hx' (l 2 - ε) (by linarith)
        have p0 : 0 < l 0 - (l 2 - ε) := by linarith
        have p1 : 0 < l 1 - (l 2 - ε) := by linarith
        rw [z2, zero_pow two_ne_zero, zero_div, add_zero, div_add_div _ _ p0.ne' p1.ne', div_le_one (by positivity)] at h3
        linarith
      have c1 : Tendsto (fun ε : ℝ => (z 0)^2*(l 1 - (l 2 - ε)) + (z 1)^2*(l 0 - (l 2 - ε))) (𝓝[>] 0)
          (𝓝 ((z 0)^2*(l 1 - (l 2 - 0)) + (z 1)^2*(l 0 - (l 2 - 0)))) :=
        ((by fun_prop : Continuous fun ε : ℝ => (z 0)^2*(l 1 - (l 2 - ε)) + (z 1)^2*(l 0 - (l 2 - ε))).tendsto 0).mono_left nhdsWithin_le_nhds
      have c2 : Tendsto (fun ε : ℝ => (l 0 - (l 2 - ε))*(l 1 - (l 2 - ε))) (𝓝[>] 0)
          (𝓝 ((l 0 - (l 2 - 0))*(l 1 - (l 2 - 0)))) :=
        ((by fun_prop : Continuous fun ε : ℝ => (l 0 - (l 2 - ε))*(l 1 - (l 2 - ε))).tendsto 0).mono_left nhdsWithin_le_nhds
      have := le_of_tendsto_of_tendsto c1 c2 (eventually_nhdsWithin_of_forall fun ε hε => hf ε hε)
      simpa using this
    have hs : ∀ j, l 2 < l j → Real.sqrt (l j - l 2) * (z j/Real.sqrt (l j - l 2)) = z j := fun j hj => by
      have : Real.sqrt (l j - l 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp
    have hq : ∀ j, l j = l 2 → z j = 0 := fun j hj => by
      have := lim j; rw [hj, sub_self] at this; nlinarith [sq_nonneg (z j)]
    refine ⟨z 0/Real.sqrt (l 0 - l 2), z 1/Real.sqrt (l 1 - l 2), ?_, ?_⟩
    · rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      rcases h12.eq_or_lt with a | a
      · rw [hq 1 a.symm]
        rcases (h12.trans h01).eq_or_lt with b | b
        · rw [hq 0 b.symm]; simp
        · have p0 : 0 < l 0 - l 2 := by linarith
          simp only [zero_pow two_ne_zero, zero_div, add_zero]
          rw [div_le_one p0]; exact lim 0
      · have p0 : 0 < l 0 - l 2 := by linarith
        have p1 : 0 < l 1 - l 2 := by linarith
        rw [div_add_div _ _ p0.ne' p1.ne', div_le_one (by positivity)]; linarith
    · change z = _
      ext j
      fin_cases j
      · rcases (h12.trans h01).eq_or_lt with b | b
        · simp [hq 0 b.symm]
        · simpa using (hs 0 b).symm
      · rcases h12.eq_or_lt with b | b
        · simp [hq 1 b.symm]
        · simpa using (hs 1 b).symm
      · simpa using z2
  · rintro ⟨p, q, hpq, h⟩ s hs
    have hs' := (hpd s).mp hs
    rw [hform s hs' x]
    change z = _ at h
    have p0 : 0 < l 0 - s := by linarith
    have p1 : 0 < l 1 - s := by linarith
    change (z 0)^2/(l 0 - s) + (z 1)^2/(l 1 - s) + (z 2)^2/(l 2 - s) ≤ 1
    have z0 : z 0 = Real.sqrt (l 0 - l 2) * p := by rw [h]; rfl
    have z1 : z 1 = Real.sqrt (l 1 - l 2) * q := by rw [h]; rfl
    have z2 : z 2 = 0 := by rw [h]; rfl
    rw [z0, z1, z2, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have a0 : (l 0 - l 2)*p^2/(l 0 - s) ≤ p^2 := by
      rw [div_le_iff₀ p0]; nlinarith [sq_nonneg p]
    have a1 : (l 1 - l 2)*q^2/(l 1 - s) ≤ q^2 := by
      rw [div_le_iff₀ p1]; nlinarith [sq_nonneg q]
    simp only [zero_pow two_ne_zero, zero_div, add_zero]; linarith

/-- **The operator.** `Tχ_Ω(x) = ∫_Ω (1/(4π|z|)) (1 + (γ/2)(1 - z₃²/|z|²)) dy`, `z = x - y`, `γ = -1/c`. -/
theorem TT_explicit {c : ℝ} (hc : c ≠ 0) {Ω : Set V} (hΩ : MeasurableSet Ω) (x : V) :
    TT c (chi Ω) x = ∫ y in Ω, 1/(4*Real.pi*R (x - y)) *
      (1 + (-1/c)/2*(1 - ((x - y) 2)^2/(R (x - y))^2)) := by
  rw [TT_kap hc, conv_set hΩ]
  congr 1; ext y
  unfold kap
  have : -1/(2*c) = (-1/c)/2 := by field_simp
  rw [this]

/-- **Lemma 5.1, last part.** `Θ_E = T(θχ_E) + q ≥ 0` in the whole space. -/
theorem IsMatched.nonneg {Ω E : Set V} {c θ : ℝ} (hc : c < 0) (ho : IsOpen Ω) (hn : Ω.Nonempty) (h : IsMatched Ω c E θ)
    (A : Mat) (b : V) (e : ℝ) (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) (x : V) :
    0 ≤ θ * TT c (chi E) x + quad A b e x := by
  obtain ⟨x0, G, hG, hE⟩ := ell_repr h.choose_spec.choose_spec.choose_spec.2.2.1
  have := (h.matched ho hn hK hG hE).nonneg hc x
  rwa [← hE] at this

#print axioms focal_eq
#print axioms TT_explicit
#print axioms IsMatched.nonneg
end OpenRange
