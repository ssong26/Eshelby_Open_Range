import Conf
import Aff
import Shape

/-! The focal criterion (Theorem 1.4), for a given matched ellipsoid. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density)

/-! ### rotations -/
theorem pd_mat {φ : V → ℝ} (h : ContDiff ℝ ∞ φ) (A : Mat) (x0 : V) (j : Fin 3) (x : V) :
    pd j (fun x => φ (A *ᵥ (x - x0))) x = ∑ k, A k j * pd k φ (A *ᵥ (x - x0)) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hL : ∀ v, L v = A *ᵥ v := fun v => Matrix.toLin'_apply A v
  have h1 : HasFDerivAt (fun x : V => A *ᵥ (x - x0)) L x := by
    have := L.hasFDerivAt (x := x - x0) |>.comp x ((hasFDerivAt_id x).sub_const x0)
    simpa [Function.comp_def, hL] using this
  have h2 := ((h.differentiable (by simp)) (A *ᵥ (x - x0))).hasFDerivAt.comp x h1
  unfold pd
  rw [show (fun x => φ (A *ᵥ (x - x0))) = φ ∘ fun x => A *ᵥ (x - x0) from rfl, h2.fderiv,
    ContinuousLinearMap.comp_apply, hL, mulVec_single_one]
  have e : A.col j = ∑ k, A k j • (Pi.single k 1 : V) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]; simp only [map_smul, smul_eq_mul]

theorem El_rot {φ : V → ℝ} (h : ContDiff ℝ ∞ φ) {A : Mat} (hA : A * Aᵀ = 1) (x0 x : V) :
    El 1 (fun x => φ (A *ᵥ (x - x0))) x = El 1 φ (A *ᵥ (x - x0)) := by
  have e1 : ∀ j, pd j (fun x => φ (A *ᵥ (x - x0))) = fun x => ∑ k, A k j * pd k φ (A *ᵥ (x - x0)) :=
    fun j => funext fun x => pd_mat h A x0 j x
  have hs : ∀ k, ContDiff ℝ ∞ (fun x => pd k φ (A *ᵥ (x - x0))) := fun k => by
    refine (pd_smooth h k).comp ?_
    have : (fun x : V => A *ᵥ (x - x0)) = fun x => LinearMap.toContinuousLinearMap (Matrix.toLin' A) (x - x0) := by
      ext1 x; exact (Matrix.toLin'_apply A _).symm
    rw [this]; exact (ContinuousLinearMap.contDiff _).comp (contDiff_id.sub contDiff_const)
  have e2 : ∀ j, pd j (pd j (fun x => φ (A *ᵥ (x - x0)))) x =
      ∑ k, A k j * ∑ i, A i j * pd i (pd k φ) (A *ᵥ (x - x0)) := by
    intro j
    rw [e1]
    have : pd j (fun x => ∑ k, A k j * pd k φ (A *ᵥ (x - x0))) x = ∑ k, A k j * pd j (fun x => pd k φ (A *ᵥ (x - x0))) x := by
      have hd : ∀ k, HasFDerivAt (fun x => A k j * pd k φ (A *ᵥ (x - x0)))
          (A k j • fderiv ℝ (fun x => pd k φ (A *ᵥ (x - x0))) x) x := fun k =>
        (((hs k).differentiable (by simp)) x).hasFDerivAt.const_mul _
      have := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hd k
      unfold pd at this ⊢
      rw [this.fderiv, ContinuousLinearMap.sum_apply]; rfl
    rw [this]
    exact Finset.sum_congr rfl fun k _ => by rw [pd_mat (pd_smooth h k)]
  have hAe : ∀ k i, A k 0 * A i 0 + A k 1 * A i 1 + A k 2 * A i 2 = (1 : Mat) k i := fun k i => by
    rw [← hA]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  unfold El
  simp only [Pi.one_apply, one_mul, e2]
  generalize A *ᵥ (x - x0) = y
  have h00 := hAe 0 0; have h11 := hAe 1 1; have h22 := hAe 2 2
  have h01 := hAe 0 1; have h02 := hAe 0 2; have h12 := hAe 1 2
  have h10 := hAe 1 0; have h20 := hAe 2 0; have h21 := hAe 2 1
  simp only [Matrix.one_apply_eq, ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne] at *
  simp only [Fin.sum_univ_three]
  linear_combination pd 0 (pd 0 φ) y * h00 + pd 1 (pd 1 φ) y * h11 + pd 2 (pd 2 φ) y * h22 +
    pd 1 (pd 0 φ) y * h01 + pd 2 (pd 0 φ) y * h02 + pd 2 (pd 1 φ) y * h12 +
    pd 0 (pd 1 φ) y * h10 + pd 0 (pd 2 φ) y * h20 + pd 1 (pd 2 φ) y * h21

theorem Subh.rot {T : V → ℝ} (hT : Subh T) {U : Mat} (h1 : Uᵀ * U = 1) (x0 : V) :
    Subh (fun y => T (U *ᵥ y + x0)) := by
  have h2 : U * Uᵀ = 1 := mul_eq_one_comm.mp h1
  have hd : U.det ≠ 0 := by intro h; have := orth_det h1; rw [h] at this; simp at this
  have hUc : Continuous fun y : V => U *ᵥ y + x0 := by unfold mulVec dotProduct; fun_prop
  have hUtc : Continuous fun x : V => Uᵀ *ᵥ (x - x0) := by unfold mulVec dotProduct; fun_prop
  refine ⟨hT.cont.comp hUc, fun φ h h0 => ?_⟩
  have hinv : ∀ y, Uᵀ *ᵥ (U *ᵥ y + x0 - x0) = y := fun y => by
    rw [add_sub_cancel_right, mulVec_mulVec, h1, one_mulVec]
  have ht : Test (fun x => φ (Uᵀ *ᵥ (x - x0))) := by
    refine ⟨h.smooth.comp ?_, ?_⟩
    · have : (fun x : V => Uᵀ *ᵥ (x - x0)) = fun x => LinearMap.toContinuousLinearMap (Matrix.toLin' Uᵀ) (x - x0) := by
        ext1 x; exact (Matrix.toLin'_apply Uᵀ _).symm
      rw [this]; exact (ContinuousLinearMap.contDiff _).comp (contDiff_id.sub contDiff_const)
    · refine HasCompactSupport.intro (h.cpt.isCompact.image hUc) fun x hx => ?_
      by_contra hh
      refine hx ⟨Uᵀ *ᵥ (x - x0), subset_tsupport _ hh, ?_⟩
      simp only [mulVec_mulVec, h2, one_mulVec, sub_add_cancel]
  have key := hT.sub _ ht (fun x => h0 _)
  have a1 := mat_int hd (fun y => T (y + x0) * El 1 (fun x => φ (Uᵀ *ᵥ (x - x0))) (y + x0))
  rw [integral_add_right_eq_self (fun x => T x * El 1 (fun x => φ (Uᵀ *ᵥ (x - x0))) x), orth_det h1, inv_one, one_mul] at a1
  rw [← a1] at key
  refine key.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
  simp only
  rw [El_rot h.smooth (by rw [transpose_transpose]; exact h1), hinv]

/-! ### ellipsoids and focal sets -/
/-- open ellipsoid with centre `x₀` and shape matrix `G` -/
def Ell (x0 : V) (G : Mat) : Set V := JohnV4.openQuad x0 G⁻¹

/-- The focal set: the intersection of all closed ellipsoids confocal with `Ell x₀ G`, whose shape
    matrices are `G - s`. -/
def focal (x0 : V) (G : Mat) : Set V :=
  {x | ∀ s : ℝ, (G - s • (1 : Mat)).PosDef → (x - x0) ⬝ᵥ ((G - s • (1 : Mat))⁻¹ *ᵥ (x - x0)) ≤ 1}

theorem diag_dot (l v : V) : v ⬝ᵥ (diagonal l *ᵥ v) = ∑ j, l j * (v j)^2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem U_dot {U : Mat} (l v : V) : v ⬝ᵥ ((U * diagonal l * Uᵀ) *ᵥ v) = ∑ j, l j * ((Uᵀ *ᵥ v) j)^2 := by
  rw [← diag_dot, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem conf_ell {T : V → ℝ} (hT : Subh T) {x0 : V} {G : Mat} (hG : G.PosDef)
    (h0 : ∀ x ∈ focal x0 G, T x = 0) : 0 ≤ ∫ x in Ell x0 G, T x := by
  obtain ⟨X⟩ := axes hG (H := G⁻¹) (nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'))
  let l := X.l
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ l ⟨0, Finset.mem_univ 0⟩
  let m := l i0
  have hm : 0 < m := X.pos i0
  have hl : ∀ j, m ≤ l j := fun j => hi0 j (Finset.mem_univ j)
  have hUU : ∀ v, X.Uᵀ *ᵥ (X.U *ᵥ v) = v := fun v => by rw [mulVec_mulVec, X.left, one_mulVec]
  have key := conf_diag (hT.rot X.left x0) hm.le hl (fun z hz => by
    apply h0
    intro s hs
    have e1 : G - s • (1:Mat) = X.U * diagonal (fun j => l j - s) * X.Uᵀ := by
      have : (diagonal (fun j => l j - s) : Mat) = diagonal l - s • 1 := by
        rw [smul_one_eq_diagonal, diagonal_sub]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, X.right, ← X.eqG]
    have hlt : ∀ j, 0 < l j - s := by
      intro j
      have hv : X.U *ᵥ (Pi.single j 1 : V) ≠ 0 := by
        intro h
        have h2 := hUU (Pi.single j 1); rw [h, mulVec_zero] at h2
        have := congrFun h2 j; simp at this
      have h3 := hs.dotProduct_mulVec_pos hv
      rw [star_trivial, e1, U_dot, hUU] at h3
      simpa [Pi.single_apply] using h3
    have e2 : (G - s • (1:Mat))⁻¹ = X.U * diagonal (fun j => (l j - s)⁻¹) * X.Uᵀ := by
      apply inv_eq_right_inv
      rw [e1]
      calc X.U * diagonal (fun j => l j - s) * X.Uᵀ * (X.U * diagonal (fun j => (l j - s)⁻¹) * X.Uᵀ)
          = X.U * (diagonal (fun j => l j - s) * (X.Uᵀ * X.U) * diagonal (fun j => (l j - s)⁻¹)) * X.Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [X.left, mul_one, diagonal_mul_diagonal]
            have : (diagonal fun j => (l j - s) * (l j - s)⁻¹ : Mat) = 1 := by
              rw [← diagonal_one]; congr 1; ext j; exact mul_inv_cancel₀ (hlt j).ne'
            rw [this, mul_one, X.right]
    rw [add_sub_cancel_right, e2, U_dot, hUU]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hz
    have hsm : s ≤ m := by have := hlt i0; change 0 < m - s at this; linarith
    have h5 : 0 ≤ l j - m := by linarith [hl j]
    rw [mul_pow, Real.sq_sqrt h5, ← mul_assoc]
    apply mul_le_of_le_one_left (sq_nonneg _)
    rw [inv_mul_le_iff₀ (hlt j)]; linarith)
  -- change of variables
  let D : V := fun j => Real.sqrt (l j)
  have hD : ∀ j, 0 < D j := fun j => Real.sqrt_pos.mpr (X.pos j)
  let A : Mat := X.U * diagonal D
  have hA : A.det ≠ 0 := by
    rw [det_mul, det_diagonal]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => (hD j).ne')
    intro h; have := orth_det X.left; rw [h] at this; simp at this
  have hEm : MeasurableSet (Ell x0 G) := (JohnV4.openQ _ _).measurableSet
  have hBm : MeasurableSet {z : V | sq z < 1} :=
    (isOpen_lt (by unfold sq; fun_prop) continuous_const).measurableSet
  have a1 := mat_int hA (fun y => (Ell x0 G).indicator T (y + x0))
  rw [integral_add_right_eq_self (fun x => (Ell x0 G).indicator T x), integral_indicator hEm] at a1
  have e : ∀ z, (Ell x0 G).indicator T (A *ᵥ z + x0) =
      {z : V | sq z < 1}.indicator (fun z => T (X.U *ᵥ (fun j => Real.sqrt (l j) * z j) + x0)) z := by
    intro z
    have e1 : A *ᵥ z = X.U *ᵥ (fun j => Real.sqrt (l j) * z j) := by
      rw [← mulVec_mulVec]; congr 1; ext j; rw [mulVec_diagonal]
    have e2 : A *ᵥ z + x0 ∈ Ell x0 G ↔ sq z < 1 := by
      change (A *ᵥ z + x0 - x0) ⬝ᵥ (G⁻¹ *ᵥ (A *ᵥ z + x0 - x0)) < 1 ↔ _
      rw [add_sub_cancel_right, X.eqH, U_dot, e1, hUU]
      have : ∑ j, (X.l j)⁻¹ * (Real.sqrt (l j) * z j)^2 = sq z :=
        Finset.sum_congr rfl fun j _ => by
          rw [mul_pow, Real.sq_sqrt (X.pos j).le]; have := (X.pos j).ne'; field_simp
      rw [this]
    by_cases hz : sq z < 1
    · rw [indicator_of_mem (e2.mpr hz), indicator_of_mem (show z ∈ {z : V | sq z < 1} from hz), e1]
    · rw [indicator_of_notMem (fun h => hz (e2.mp h)), indicator_of_notMem (show z ∉ {z : V | sq z < 1} from hz)]
  simp only [e] at a1
  rw [integral_indicator hBm] at a1
  rw [a1] at key
  have := abs_pos.mpr hA
  exact nonneg_of_mul_nonneg_right key (inv_pos.mpr this)

/-! ### a quadratic polynomial that vanishes on an open set -/
theorem quad_zero {A : Mat} {b : V} {e : ℝ} {U : Set V} (hU : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, quad A b e x = 0) (x : V) : quad A b e x = 0 := by
  obtain ⟨y, hy⟩ := hn
  let v := x - y
  let β := y ⬝ᵥ (A *ᵥ v) + v ⬝ᵥ (A *ᵥ y) + b ⬝ᵥ v
  let g := v ⬝ᵥ (A *ᵥ v)
  have e1 : ∀ t : ℝ, quad A b e (y + t • v) = quad A b e y + t*β + t^2*g := by
    intro t; unfold quad
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, β, g]
    ring
  have hc : Continuous fun t : ℝ => y + t • v := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ U := hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hy)
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.mp h1
  have p1 := h _ (hr1 (y := r/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith))
  have p2 := h _ (hr1 (y := -(r/2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith))
  rw [e1, h y hy] at p1 p2
  have hg : g = 0 := by
    have : r^2*g = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hβ : β = 0 := by
    have : r*β = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  have := e1 1
  rw [one_smul, show y + v = x from add_sub_cancel y x, h y hy, hg, hβ] at this
  rw [this]; ring

/-! ### the matched ellipsoid -/
theorem TT_shift (c : ℝ) (x0 : V) (G : Mat) (x : V) : TT c (chi (Ell x0 G)) x = TT c (chi (EG G)) (x - x0) := by
  have h1 : JohnV4.shift (Ell x0 G) x0 = EG G := by
    ext y; change (y + x0 - x0) ⬝ᵥ (G⁻¹ *ᵥ (y + x0 - x0)) < 1 ↔ _; rw [add_sub_cancel_right]; rfl
  have h2 := GeminiEshelbyV4.conv_indicator_shift (Ell x0 G) (Pole.k c) x0 (x - x0)
  rw [h1, sub_add_cancel] at h2
  unfold TT chi; rw [h2]

/-- `Ell x₀ G` with density `θ` matches the polynomial `q`: `θ Tχ_E + q = 0` in `E`. -/
def Matched (c : ℝ) (q : V → ℝ) (x0 : V) (G : Mat) (θ : ℝ) : Prop :=
  G.PosDef ∧ 0 < θ ∧ ∀ x ∈ Ell x0 G, θ * TT c (chi (Ell x0 G)) x + q x = 0

theorem quad_shift (A : Mat) (e : ℝ) (x0 x : V) : quad A 0 e (x - x0) =
    quad A (-(A *ᵥ x0) - x0 ᵥ* A) (quad A 0 e x0) x := by
  unfold quad
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, zero_dotProduct, neg_dotProduct]
  have h1 : (A *ᵥ x0) ⬝ᵥ x = x ⬝ᵥ (A *ᵥ x0) := dotProduct_comm _ _
  have h2 : (x0 ᵥ* A) ⬝ᵥ x = x0 ⬝ᵥ (A *ᵥ x) := (dotProduct_mulVec _ _ _).symm
  rw [h1, h2]; ring

theorem Ell_ne (x0 : V) (G : Mat) : x0 ∈ Ell x0 G := by
  change (x0 - x0) ⬝ᵥ (G⁻¹ *ᵥ (x0 - x0)) < 1; simp

/-- `Θ_E ≥ 0` in the whole space. -/
theorem Matched.nonneg {c : ℝ} (hc : c < 0) {A : Mat} {b : V} {e : ℝ} {x0 : V} {G : Mat} {θ : ℝ}
    (h : Matched c (quad A b e) x0 G θ) (x : V) : 0 ≤ θ * TT c (chi (Ell x0 G)) x + quad A b e x := by
  obtain ⟨hG, hθ, h1⟩ := h
  have hδ : 0 ≤ -1/(2*c) := div_nonneg_of_nonpos (by norm_num) (by linarith)
  let P := PP (-1/(2*c)) G; let τ := tau (-1/(2*c)) G
  let A1 := -P; let b1 : V := -(A1 *ᵥ x0) - x0 ᵥ* A1; let e1 := quad A1 0 τ x0
  have q1 : ∀ x, τ - (x - x0) ⬝ᵥ (P *ᵥ (x - x0)) = quad A1 b1 e1 x := by
    intro x; rw [← quad_shift]; unfold quad; simp only [A1]
    rw [neg_mulVec, dotProduct_neg, zero_dotProduct]; ring
  have q2 : ∀ x, quad (θ • A1 + A) (θ • b1 + b) (θ*e1 + e) x = θ * quad A1 b1 e1 x + quad A b e x := by
    intro x; unfold quad
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have h2 := quad_zero (A := θ • A1 + A) (b := θ • b1 + b) (e := θ*e1 + e) (JohnV4.openQ x0 G⁻¹) ⟨x0, Ell_ne x0 G⟩ (fun x hx => by
    have a := h1 x hx
    have hx' : (x - x0) ⬝ᵥ (G⁻¹ *ᵥ (x - x0)) < 1 := hx
    rw [TT_shift, TT_kap hc.ne, EG_in hδ hG hx'.le] at a
    rw [q2, ← q1]; exact a) x
  rw [q2, ← q1] at h2
  rw [TT_shift, TT_kap hc.ne]
  have h3 := EG_ge hδ hG (x - x0)
  have := mul_le_mul_of_nonneg_left h3 hθ.le
  linarith

theorem LipDom.interior_closure {Ω : Set V} (ho : IsOpen Ω) (hL : LipDom Ω) : interior (closure Ω) = Ω := by
  apply Subset.antisymm _ (interior_maximal subset_closure ho)
  intro p hp
  by_contra hn
  have hf : p ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨interior_subset hp, hn⟩
  obtain ⟨e, g, K, hg, hev⟩ := hL p hf
  have h2 := chart_frontier ho hg.continuous hf hev
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.mp (hev.and (isOpen_interior.mem_nhds hp))
  let v : V := e.symm (0, 1)
  have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ W := hc.continuousAt.preimage_mem_nhds (by simpa using hWo.mem_nhds hpW)
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.mp h1
  have p2 := hr1 (y := -(r/2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
  let y := p + (-(r/2)) • v
  have hey : e y = e p + (-(r/2)) • ((0, 1) : (Fin 2 → ℝ) × ℝ) := by
    simp only [y, map_add, map_smul, v, ContinuousLinearEquiv.apply_symm_apply]
  have hlow : (e y).2 < g (e y).1 := by
    rw [hey]; simp [h2]; linarith
  have hO : IsOpen (W ∩ {z : V | (e z).2 < g (e z).1}) :=
    hWo.inter (isOpen_lt (by fun_prop) (hg.continuous.comp (by fun_prop)))
  obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff.mp (interior_subset (hW y p2).2) _ hO ⟨p2, hlow⟩
  have := (hW z hz.1).1.mp hzΩ
  exact lt_asymm this hz.2

theorem Ell_interior {x0 : V} {G : Mat} (hG : G.PosDef) : interior (closure (Ell x0 G)) = Ell x0 G := by
  apply Subset.antisymm _ (interior_maximal subset_closure (JohnV4.openQ _ _))
  have hc : Continuous fun x : V => (x - x0) ⬝ᵥ (G⁻¹ *ᵥ (x - x0)) := by unfold mulVec dotProduct; fun_prop
  have h1 : closure (Ell x0 G) ⊆ {x | (x - x0) ⬝ᵥ (G⁻¹ *ᵥ (x - x0)) ≤ 1} :=
    closure_minimal (fun x hx => (show (x - x0) ⬝ᵥ (G⁻¹ *ᵥ (x - x0)) < 1 from hx).le) (isClosed_le hc continuous_const)
  intro x hx
  by_contra hn
  have h2 : 1 ≤ (x - x0) ⬝ᵥ (G⁻¹ *ᵥ (x - x0)) := not_lt.mp hn
  have hc2 : Continuous fun t : ℝ => x + t • (x - x0) := by fun_prop
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, x + t • (x - x0) ∈ interior (closure (Ell x0 G)) :=
    hc2.continuousAt.preimage_mem_nhds (by
      rw [zero_smul, add_zero]; exact isOpen_interior.mem_nhds hx)
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.mp h3
  have h4 := h1 (interior_subset (hr1 (y := r/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)))
  have h5 : (x + (r/2) • (x - x0) - x0) ⬝ᵥ (G⁻¹ *ᵥ (x + (r/2) • (x - x0) - x0)) ≤ 1 := h4
  have e : x + (r/2) • (x - x0) - x0 = (1 + r/2) • (x - x0) := by rw [add_smul, one_smul]; abel
  rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h5
  have h6 : (1 + r/2) * 1 ≤ (1 + r/2) * ((x - x0) ⬝ᵥ (G⁻¹ *ᵥ (x - x0))) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h7 : (1 + r/2) * ((1 + r/2) * 1) ≤ (1 + r/2) * ((1 + r/2) * ((x - x0) ⬝ᵥ (G⁻¹ *ᵥ (x - x0)))) :=
    mul_le_mul_of_nonneg_left h6 (by linarith)
  nlinarith

theorem ae_open_sub {A B : Set V} (hA : IsOpen A) (h : ∀ᵐ x ∂(volume : Measure V), x ∈ A → x ∈ B) : A ⊆ closure B := by
  intro x hx
  by_contra hn
  have hO : IsOpen (A \ closure B) := hA.sdiff isClosed_closure
  have h0 : volume (A \ closure B) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp h)
    exact fun hh => hy.2 (subset_closure (hh hy.1))
  exact (hO.measure_pos volume ⟨x, hx, hn⟩).ne' h0

/-- the energy identity and its consequence -/
theorem energy_eq' {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : interior (closure Ω) = Ω)
    {c : ℝ} (hc : c < 0) {A : Mat} {b : V} {e : ℝ}
    (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) {x0 : V} {G : Mat} {θ : ℝ}
    (hM : Matched c (quad A b e) x0 G θ)
    (h0 : 0 ≤ ∫ x in Ell x0 G, (TT c (chi Ω) x + quad A b e x)) : Ω = Ell x0 G := by
  have hEo : IsOpen (Ell x0 G) := JohnV4.openQ _ _
  have hEb : Bornology.IsBounded (Ell x0 G) := by
    have : Ell x0 G = (fun x => x + x0) '' EG G := by
      ext x; constructor
      · intro h; exact ⟨x - x0, h, sub_add_cancel x x0⟩
      · rintro ⟨y, hy, rfl⟩
        change (y + x0 - x0) ⬝ᵥ (G⁻¹ *ᵥ (y + x0 - x0)) < 1; rw [add_sub_cancel_right]; exact hy
    rw [this]
    exact ((EG_bdd hM.1).isCompact_closure.image (by fun_prop : Continuous fun x : V => x + x0)).isBounded.subset
      (image_mono subset_closure)
  have hρ := chi_density ho.measurableSet hb
  have hρE := chi_density hEo.measurableSet hEb
  let σ : V → ℝ := fun x => θ * chi (Ell x0 G) x - chi Ω x
  have hσ : Density σ := by
    obtain ⟨C1, h1⟩ := hρ.bound; obtain ⟨C2, h2⟩ := hρE.bound
    refine ⟨(hρE.meas.const_mul θ).sub hρ.meas, ⟨abs θ * C2 + C1, fun x => ?_⟩, (hρE.supp.mul_left).sub hρ.supp⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ (h1 x))
    rw [norm_mul, Real.norm_eq_abs θ]; exact mul_le_mul_of_nonneg_left (h2 x) (abs_nonneg _)
  let TE := fun x => θ * TT c (chi (Ell x0 G)) x + quad A b e x
  let TO := fun x => TT c (chi Ω) x + quad A b e x
  have hTT : ∀ x, TT c σ x = TE x - TO x := by
    intro x
    have i1 := (Pole.absolute hρE (Pole.kLI c) x).const_mul θ
    have i2 := Pole.absolute hρ (Pole.kLI c) x
    have h9 := integral_sub i1 i2
    rw [integral_const_mul] at h9
    have : conv σ (Pole.k c) x = θ * conv (chi (Ell x0 G)) (Pole.k c) x - conv (chi Ω) (Pole.k c) x := by
      unfold Pole.conv; rw [← h9]; congr 1; ext y; simp only [σ]; ring
    simp only [TE, TO, TT]; rw [this]; ring
  have cq := (quad_smooth A b e).continuous
  have cE : Continuous TE := (continuous_const.mul (TT_cont hρE c)).add cq
  have cO : Continuous TO := (TT_cont hρ c).add cq
  have cD : Continuous fun x => TE x - TO x := cE.sub cO
  have int : ∀ {S : Set V}, Bornology.IsBounded S → ∀ {f : V → ℝ}, Continuous f → IntegrableOn f S := by
    intro S hS f hf
    exact (hf.continuousOn.integrableOn_compact hS.isCompact_closure).mono_set subset_closure
  have i1 : Integrable fun x => chi (Ell x0 G) x * (TE x - TO x) := by
    have := (integrable_indicator_iff hEo.measurableSet).mpr (int hEb cD)
    refine this.congr (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ Ell x0 G <;> simp [chi, h]
  have i2 : Integrable fun x => chi Ω x * (TE x - TO x) := by
    have := (integrable_indicator_iff ho.measurableSet).mpr (int hb cD)
    refine this.congr (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ Ω <;> simp [chi, h]
  have en : ∫ x, σ x * TT c σ x = -(θ * ∫ x in Ell x0 G, TO x) - ∫ x in Ω, TE x := by
    have e1 : ∀ x, σ x * TT c σ x = θ * (chi (Ell x0 G) x * (TE x - TO x)) - chi Ω x * (TE x - TO x) := by
      intro x; rw [hTT]; simp only [σ]; ring
    simp only [e1]
    rw [integral_sub (i1.const_mul θ) i2, integral_const_mul, chi_int hEo.measurableSet, chi_int ho.measurableSet,
      integral_sub (int hEb cE) (int hEb cO), integral_sub (int hb cE) (int hb cO)]
    have z1 : ∫ x in Ell x0 G, TE x = 0 := by
      rw [setIntegral_congr_fun hEo.measurableSet (g := fun _ => 0) (fun x hx => hM.2.2 x hx)]; simp
    have z2 : ∫ x in Ω, TO x = 0 := by
      rw [setIntegral_congr_fun ho.measurableSet (g := fun _ => 0) (fun x hx => hK x hx)]; simp
    rw [z1, z2]; ring
  obtain ⟨p1, p2⟩ := energy_pos hσ hc
  have n1 : 0 ≤ ∫ x in Ω, TE x := integral_nonneg fun x => hM.nonneg hc x
  have n2 : 0 ≤ θ * ∫ x in Ell x0 G, TO x := mul_nonneg hM.2.1.le h0
  have hz := p2 (le_antisymm (by rw [en]; linarith) p1)
  have s1 : Ω ⊆ closure (Ell x0 G) := by
    apply ae_open_sub ho
    filter_upwards [hz] with x hx h1
    by_contra h2
    simp [σ, chi, h1, h2] at hx
  have s2 : Ell x0 G ⊆ closure Ω := by
    apply ae_open_sub hEo
    filter_upwards [hz] with x hx h1
    by_contra h2
    simp [σ, chi, h1, h2] at hx
    exact hM.2.1.ne' hx
  apply Subset.antisymm
  · rw [← Ell_interior hM.1]; exact interior_maximal s1 ho
  · rw [← hL]; exact interior_maximal s2 hEo

theorem energy_eq {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω)
    {c : ℝ} (hc : c < 0) {A : Mat} {b : V} {e : ℝ}
    (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) {x0 : V} {G : Mat} {θ : ℝ}
    (hM : Matched c (quad A b e) x0 G θ)
    (h0 : 0 ≤ ∫ x in Ell x0 G, (TT c (chi Ω) x + quad A b e x)) : Ω = Ell x0 G :=
  energy_eq' ho hb (hL.interior_closure ho) hc hK hM h0

/-- `Θ_Ω` is subharmonic -/
theorem theta_subh {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω) (hn : Ω.Nonempty)
    {c : ℝ} (hc : c < 0) {p : V} {d : ℝ} (hF : ∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d)
    {A : Mat} {b : V} {e : ℝ} (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) :
    Subh (fun x => TT c (chi Ω) x + quad A b e x) := by
  refine ⟨(TT_cont (chi_density ho.measurableSet hb) c).add (quad_smooth A b e).continuous, fun φ h h0 => ?_⟩
  refine le_trans ?_ (theta_sub ho hb hF hK hc hL hn h h0)
  rw [sub_nonneg]
  exact setIntegral_le_integral h.integrable (Eventually.of_forall h0)

/-- **Theorem 1.4**, in terms of the potentials. -/
theorem focal_pot {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω) (hn : Ω.Nonempty)
    {c : ℝ} (hc : c < 0) {p : V} {d : ℝ} (hF : ∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d)
    {A : Mat} {b : V} {e : ℝ} (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0)
    {x0 : V} {G : Mat} {θ : ℝ} (hM : Matched c (quad A b e) x0 G θ) (hf : focal x0 G ⊆ closure Ω) :
    Ω = Ell x0 G := by
  have hS := theta_subh ho hb hL hn hc hF hK
  refine energy_eq ho hb hL hc hK hM (conf_ell hS hM.1 fun x hx => ?_)
  have : closure Ω ⊆ {x | TT c (chi Ω) x + quad A b e x = 0} :=
    closure_minimal hK (isClosed_eq hS.cont continuous_const)
  exact this (hf hx)

end OpenRange
