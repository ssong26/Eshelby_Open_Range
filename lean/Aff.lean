import InteriorAffine
import EndToEnd
import Ell

/-! From the strain to the two potentials: inside `Ω` the first is affine, the second quadratic.
    The first part follows the interior computation of the earlier package. -/

open MeasureTheory Filter Set Metric Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace GeminiEshelbyV4

theorem const_ind {K : Set V} (hK : IsCompact K) (C : ℝ) :
    Integrable (K.indicator (fun _ => C)) :=
  (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)

set_option maxHeartbeats 1000000 in
theorem off_affine {U : Set V} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_ne : U.Nonempty)
    {ρ : V → ℝ} (hρ : Pole.Density ρ) (hzero : ∀ y ∈ U, ρ y = 0) (ν c : ℝ)
    (h1ν : 1 - ν ≠ 0) (h12ν : 1 - 2 * ν ≠ 0) (M0 : M) (m0 : V)
    (hv : ∀ x ∈ U, vField ν c ρ x = M0 *ᵥ x + m0) :
    ∃ (cF : V) (dF : ℝ) (S : M) (s : V), (∀ x ∈ U, Pole.conv ρ Pole.f x = cF ⬝ᵥ x + dF) ∧
      Sᵀ = S ∧ ∀ x ∈ U, ∀ j, Pole.conv ρ (Pole.grad c j) x = (S *ᵥ x) j + s j := by
  have hdB (x : V) (hx : x ∈ U) (j k : J) :
      HasDerivAt (fun t => BField c ρ (Pole.line k x t) j)
        (Pole.conv ρ (db c j k) x) 0 :=
    conv_hasDerivAt_off_support hρ (Pole.bOff c j) (dbOff c j k) hU_open hzero k
      (hasDerivAt_b c j k) hx
  have hdF (x : V) (hx : x ∈ U) (k : J) :
      HasDerivAt (fun t => Pole.conv ρ Pole.f (Pole.line k x t))
        (Pole.conv ρ (df k) x) 0 :=
    conv_hasDerivAt_off_support hρ Pole.fOff (dfOff k) hU_open hzero k
      (hasDerivAt_f k) hx
  have hdv_aff (x : V) (hx : x ∈ U) (j k : J) :
      HasDerivAt (fun t => vField ν c ρ (Pole.line k x t) j) (M0 j k) 0 := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, Pole.line k x t ∈ U :=
      (Pole.lineCont k x).continuousAt.preimage_mem_nhds (by simpa [Pole.line] using hU_open.mem_nhds hx)
    have hlin : HasDerivAt (fun t => (M0 *ᵥ Pole.line k x t + m0) j) (M0 j k) 0 := by
      have heq : (fun t => (M0 *ᵥ Pole.line k x t + m0) j) =
          fun t => (M0 *ᵥ x + m0) j + t * M0 j k := by
        funext t
        rw [Pole.line, mulVec_add, mulVec_smul, mulVec_single_one]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
        ring
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M0 j k)).const_add ((M0 *ᵥ x + m0) j)
    refine hlin.congr_of_eventuallyEq (hmem.mono fun t ht => ?_)
    exact congrFun (hv _ ht) j
  have hdv_conv (x : V) (hx : x ∈ U) (j k : J) :
      HasDerivAt (fun t => vField ν c ρ (Pole.line k x t) j)
        (Pole.conv ρ (db c j k) x -
          (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ (df k) x) 0 := by
    exact (hdB x hx j k).sub ((hdF x hx k).const_mul ((1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0)))
  have hM_eq (x : V) (hx : x ∈ U) (j k : J) :
      M0 j k = Pole.conv ρ (db c j k) x -
        (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ (df k) x :=
    (hdv_aff x hx j k).unique (hdv_conv x hx j k)
  have hint_off (x : V) (hx : x ∈ U) {g : V → ℝ} (hg : Pole.Off g) :
      Integrable (fun y => g (x - y) * ρ y) := by
    have hne_y (y : V) (hy : y ∈ tsupport ρ) : x - y ≠ 0 := by
      intro h0
      have hxy : y = x := (sub_eq_zero.mp h0).symm
      rw [hxy] at hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hU_open.mem_nhds hx) hzero)) hy
    have hcont : ContinuousOn (fun y => g (x - y)) (tsupport ρ) := fun y hy =>
      ((hg _ (hne_y y hy)).comp (f := fun y => x - y) (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    obtain ⟨M1, hM1⟩ := hρ.supp.isCompact.exists_bound_of_continuousOn hcont
    obtain ⟨Cρ, hCρ⟩ := hρ.bound
    have hmg : Measurable g := measurable_of_measurable_on_compl_singleton 0
      (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hg z hz).continuousWithinAt)).measurable
    refine (const_ind hρ.supp.isCompact (max M1 0 * Cρ)).mono'
      (((hmg.comp (measurable_const.sub measurable_id)).mul hρ.meas).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ tsupport ρ
    · rw [Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul ((hM1 y hy).trans (le_max_left _ _)) (hCρ y) (norm_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
  have hdivB (x : V) (hx : x ∈ U) : (∑ j : J, Pole.conv ρ (db c j j) x) = 0 := by
    have hne_y (y : V) (hy : y ∈ tsupport ρ) : x - y ≠ 0 := by
      intro h0
      have hxy : y = x := (sub_eq_zero.mp h0).symm
      rw [hxy] at hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hU_open.mem_nhds hx) hzero)) hy
    unfold Pole.conv
    rw [← integral_finsetSum _ (fun j _ => hint_off x hx (dbOff c j j))]
    have hzero_int : (fun y => ∑ j : J, db c j j (x - y) * ρ y) = fun _ => 0 := by
      funext y
      by_cases hy : y ∈ tsupport ρ
      · rw [← Finset.sum_mul, sum_db_diag_eq_zero c (hne_y y hy), zero_mul]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hzero_int, integral_zero]
  have hcurlB (x : V) (hx : x ∈ U) {k : J} (hk : k ≠ 2) :
      Pole.conv ρ (db c 2 k) x - Pole.conv ρ (db c k 2) x = -Pole.conv ρ (df k) x := by
    have hne_y (y : V) (hy : y ∈ tsupport ρ) : x - y ≠ 0 := by
      intro h0
      have hxy : y = x := (sub_eq_zero.mp h0).symm
      rw [hxy] at hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hU_open.mem_nhds hx) hzero)) hy
    unfold Pole.conv
    rw [← integral_sub (hint_off x hx (dbOff c 2 k)) (hint_off x hx (dbOff c k 2)), ← integral_neg]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only
    by_cases hy : y ∈ tsupport ρ
    · rw [← sub_mul, db_curl_eq_neg_df c hk (hne_y y hy), neg_mul]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let cF : V := fun k =>
    if k = 2 then -M0.trace / (1 - 2 * ν)
    else -(M0 2 k - M0 k 2) / (2 * (1 - ν))
  have hdF_const (x : V) (hx : x ∈ U) (k : J) :
      HasDerivAt (fun t => Pole.conv ρ Pole.f (Pole.line k x t)) (cF k) 0 := by
    have h1 := hdF x hx k
    have heq : Pole.conv ρ (df k) x = cF k := by
      by_cases hk : k = 2
      · subst hk
        have htr : M0.trace = -(1 - 2 * ν) * Pole.conv ρ (df 2) x := by
          rw [Matrix.trace, Fin.sum_univ_three]
          have h0 := hM_eq x hx 0 0
          have h1' := hM_eq x hx 1 1
          have h2' := hM_eq x hx 2 2
          have hd0 := hdivB x hx
          rw [Fin.sum_univ_three] at hd0
          simp only [Matrix.diag_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            zero_mul, mul_zero, sub_zero] at h0 h1' h2' ⊢
          linarith
        simp only [cF, ↓reduceIte, htr]
        field_simp [h12ν]
      · have h2k := hM_eq x hx 2 k
        have hk2 := hM_eq x hx k 2
        have hcurl := hcurlB x hx hk
        have hk' : (2 : J) ≠ k := Ne.symm hk
        simp only [hk', ↓reduceIte, zero_mul, mul_zero, sub_zero] at h2k hk2 ⊢
        simp only [cF, hk, ↓reduceIte]
        have hdiff : M0 2 k - M0 k 2 = -(2 * (1 - ν)) * Pole.conv ρ (df k) x := by linarith
        rw [hdiff]
        field_simp [h1ν]
    rwa [heq] at h1
  obtain ⟨dF, hF_aff⟩ := affine_of_const_partial_deriv hU_open hU_conn hU_ne cF hdF_const
  let S : M := Matrix.of fun j k =>
    M0 j k + (1 + (1 - 2 * ν)) * (if 2 = j then (1 : ℝ) else 0) * cF k
  let s : V := fun j =>
    m0 j + (1 + (1 - 2 * ν)) * (if 2 = j then (1 : ℝ) else 0) * dF
  refine ⟨cF, dF, S, s, hF_aff, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hU_ne
    have hcf : ∀ k, cF k = Pole.conv ρ (df k) x := fun k => (hdF_const x hx k).unique (hdF x hx k)
    have hS : ∀ j k, S j k = Pole.conv ρ (db c j k) x + (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ (df k) x := by
      intro j k; simp only [S, Matrix.of_apply, hM_eq x hx j k, hcf]; ring
    have hsym : ∀ j k, j ≠ 2 → k ≠ 2 → Pole.conv ρ (db c j k) x = Pole.conv ρ (db c k j) x := by
      intro j k hj hk
      unfold Pole.conv; congr 1; ext y; congr 1
      have hj' : ¬ (2 : J) = j := fun h => hj h.symm
      have hk' : ¬ (2 : J) = k := fun h => hk h.symm
      have : (if j = k then (1:ℝ) else 0) = if k = j then (1:ℝ) else 0 := by simp only [eq_comm]
      unfold db; rw [this]; simp only [hj', hk', if_false]; ring
    ext j k
    rw [Matrix.transpose_apply, hS, hS]
    by_cases hj : j = 2 <;> by_cases hk : k = 2
    · rw [hj, hk]
    · subst hj; have := hcurlB x hx hk
      have hk' : ¬ (2 : J) = k := fun h => hk h.symm
      simp only [hk', if_true, if_false]; linarith
    · subst hk; have := hcurlB x hx hj
      have hj' : ¬ (2 : J) = j := fun h => hj h.symm
      simp only [hj', if_true, if_false]; linarith
    · have hj' : ¬ (2 : J) = j := fun h => hj h.symm
      have hk' : ¬ (2 : J) = k := fun h => hk h.symm
      simp only [hj', hk', if_false, zero_mul, add_zero]; exact hsym k j hk hj
  · intro x hx j
    have hvx := congrFun (hv x hx) j
    have hfx := hF_aff x hx
    unfold vField at hvx
    have hg : Pole.conv ρ (Pole.grad c j) x = BField c ρ x j + (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ Pole.f x := by
      have i1 := Pole.absolute hρ (Pole.bLI c j) x
      have i2 := (Pole.absolute hρ Pole.fLI x).const_mul (if 2 = j then (1 : ℝ) else 0)
      unfold BField
      have h9 := integral_add i1 i2
      rw [integral_const_mul] at h9
      unfold Pole.conv
      rw [← h9]; congr 1; ext y; unfold Pole.grad; ring
    have e : (S *ᵥ x) j = (M0 *ᵥ x) j + (1 + (1 - 2 * ν)) * (if 2 = j then (1 : ℝ) else 0) * (cF ⬝ᵥ x) := by
      simp only [S, mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Fin.sum_univ_three]; ring
    rw [hg, e]
    simp only [s, Pi.add_apply] at hvx ⊢
    rw [hfx] at hvx ⊢
    linear_combination hvx

end GeminiEshelbyV4

namespace OpenRange
open Pole (R conv Density Off line)
open GeminiEshelbyV4 (vField)

theorem quad_line (A : Mat) (b : V) (d : ℝ) (j : Fin 3) (x : V) :
    HasDerivAt (fun t => quad A b d (line j x t)) ((A *ᵥ x) j + (x ᵥ* A) j + b j) 0 := by
  have e : (fun t : ℝ => quad A b d (line j x t)) = fun t =>
      quad A b d x + t * ((A *ᵥ x) j + (x ᵥ* A) j + b j) + t^2 * A j j := by
    ext t
    unfold quad Pole.line
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.mulVec_single_one, single_dotProduct,
      dotProduct_single, one_mul, mul_one]
    have h1 : x ⬝ᵥ A.col j = (x ᵥ* A) j := rfl
    rw [h1]; simp; ring
  rw [e]
  have := (((hasDerivAt_id (0:ℝ)).mul_const ((A *ᵥ x) j + (x ᵥ* A) j + b j)).const_add (quad A b d x)).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (A j j))
  refine HasDerivAt.congr_deriv (f := fun t => _) this ?_
  simp

/-- a function with symmetric affine gradient is quadratic -/
theorem quad_of_grad {U : Set V} (hU : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    {g : V → ℝ} {S : Mat} (hS : Sᵀ = S) {s : V}
    (h : ∀ x ∈ U, ∀ j, HasDerivAt (fun t => g (line j x t)) ((S *ᵥ x) j + s j) 0) :
    ∃ e, ∀ x ∈ U, g x = quad ((1/2:ℝ) • S) s e x := by
  obtain ⟨e, he⟩ := GeminiEshelbyV4.affine_of_const_partial_deriv hU hc hn (φ := fun x => g x - quad ((1/2:ℝ) • S) s 0 x) 0
    (fun x hx j => by
      have := (h x hx j).sub (quad_line ((1/2:ℝ) • S) s 0 j x)
      refine HasDerivAt.congr_deriv (f := fun t => _) this ?_
      have h1 : x ᵥ* S = S *ᵥ x := by rw [← mulVec_transpose, hS]
      rw [smul_mulVec, vecMul_smul, h1]; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring)
  refine ⟨e, fun x hx => ?_⟩
  have := he x hx
  rw [zero_dotProduct, zero_add] at this
  have h2 : quad ((1/2:ℝ) • S) s e x = quad ((1/2:ℝ) • S) s 0 x + e := by unfold quad; ring
  rw [h2]; linarith

theorem line_mem {U : Set V} (hU : IsOpen U) {x : V} (hx : x ∈ U) (j : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ), line j x t ∈ U :=
  (Pole.lineCont j x).continuousAt.preimage_mem_nhds (by simpa [Pole.line] using hU.mem_nhds hx)

theorem grad_split {ρ : V → ℝ} (hρ : Density ρ) (c : ℝ) (j : Fin 3) (x : V) :
    conv ρ (Pole.grad c j) x = conv ρ (Pole.b c j) x + (if 2 = j then (1 : ℝ) else 0) * conv ρ Pole.f x := by
  have i1 := Pole.absolute hρ (Pole.bLI c j) x
  have i2 := (Pole.absolute hρ Pole.fLI x).const_mul (if 2 = j then (1 : ℝ) else 0)
  have h9 := integral_add i1 i2
  rw [integral_const_mul] at h9
  unfold Pole.conv
  rw [← h9]; congr 1; ext y; unfold Pole.grad; ring

theorem kap_n (ρ : V → ℝ) (x : V) : conv ρ Pole.n x = -conv ρ (kap 0) x := by
  rw [← f_kap]; unfold Pole.conv; rw [← integral_neg]; congr 1; ext y; ring

/-- fields of an ellipsoid with centre 0 -/
theorem EG_fields {c : ℝ} (hc : c < 0) {G : Mat} (hG : G.PosDef) :
    ∃ (p : V) (A : Mat) (S : Mat) (s : V) (e : ℝ), (∀ x ∈ EG G, conv (chi (EG G)) Pole.f x = p ⬝ᵥ x) ∧
      (∀ x ∈ EG G, conv (chi (EG G)) (Pole.k c) x = quad A 0 e x) ∧
      ∀ x ∈ EG G, ∀ j, conv (chi (EG G)) (Pole.grad c j) x = (S *ᵥ x) j + s j := by
  have hρ := chi_density (EG_open G).measurableSet (EG_bdd hG)
  have hδ : 0 ≤ -1/(2*c) := div_nonneg_of_nonpos (by norm_num) (by linarith)
  have q0 : ∀ x ∈ EG G, conv (chi (EG G)) Pole.n x = quad (PP 0 G) 0 (-tau 0 G) x := by
    intro x hx
    have hx' : x ⬝ᵥ (G⁻¹ *ᵥ x) < 1 := hx
    rw [kap_n, EG_in le_rfl hG hx'.le]; unfold quad; rw [zero_dotProduct]; ring
  have q1 : ∀ x ∈ EG G, conv (chi (EG G)) (Pole.k c) x =
      quad ((-c) • PP (-1/(2*c)) G) 0 (c*tau (-1/(2*c)) G) x := by
    intro x hx
    have hx' : x ⬝ᵥ (G⁻¹ *ᵥ x) < 1 := hx
    have h1 := TT_kap hc.ne (chi (EG G)) x
    rw [EG_in hδ hG hx'.le] at h1
    unfold TT at h1
    rw [div_eq_iff hc.ne] at h1
    rw [h1]; unfold quad
    rw [zero_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  let A0 := PP 0 G; let A1 := (-c) • PP (-1/(2*c)) G
  refine ⟨fun k => A0 2 k + A0 k 2, A1, A1 + A1ᵀ, 0, _, ?_, q1, ?_⟩
  · intro x hx
    have h1 := GeminiEshelbyV4.hasDerivAt_conv_n hρ x
    have h2 := (quad_line A0 0 (-tau 0 G) 2 x).congr_of_eventuallyEq
      ((line_mem (EG_open G) hx 2).mono fun t ht => q0 _ ht)
    rw [h1.unique h2]
    simp only [mulVec, vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply]; ring
  · intro x hx j
    have h1 := GeminiEshelbyV4.hasDerivAt_conv_k hρ c j x
    have h2 := (quad_line A1 0 (c*tau (-1/(2*c)) G) j x).congr_of_eventuallyEq
      ((line_mem (EG_open G) hx j).mono fun t ht => q1 _ ht)
    rw [h1.unique h2, add_mulVec, mulVec_transpose]; rfl

theorem conv_sdiff {s t : Set V} (hsm : MeasurableSet s) (hsb : Bornology.IsBounded s)
    (htm : MeasurableSet t) (htb : Bornology.IsBounded t) (hsub : s ⊆ t) {k : V → ℝ}
    (hk : LocallyIntegrable k volume) (x : V) :
    conv (chi (t \ s)) k x = conv (chi t) k x - conv (chi s) k x := by
  unfold Pole.conv
  rw [← integral_sub (Pole.absolute (chi_density htm htb) hk x) (Pole.absolute (chi_density hsm hsb) hk x)]
  congr 1; ext y
  have : chi (t \ s) y = chi t y - chi s y := by
    unfold chi
    by_cases h1 : y ∈ s
    · simp [h1, hsub h1]
    · by_cases h2 : y ∈ t <;> simp [h1, h2]
  rw [this]; ring

theorem big_ball {Ω : Set V} (hb : Bornology.IsBounded Ω) : ∃ G : Mat, G.PosDef ∧ Ω ⊆ EG G := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  let r := 2*|C|+1
  have hr : 0 < r := by positivity
  refine ⟨(r^2) • 1, PosDef.one.smul (by positivity), fun x hx => ?_⟩
  change x ⬝ᵥ (((r^2) • (1:Mat))⁻¹ *ᵥ x) < 1
  have h1 : ((r^2) • (1:Mat))⁻¹ = (r^2)⁻¹ • 1 := by
    apply inv_eq_left_inv; rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [h1, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_lt_iff₀ (by positivity), mul_one]
  have h2 : ∀ j, (x j)^2 ≤ C^2 := fun j => by
    have := (norm_le_pi_norm x j).trans (hC x hx)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have := h2 0; have := h2 1; have := h2 2
  have h3 : 0 ≤ |C| := abs_nonneg C
  have h4 : C^2 = |C|^2 := (sq_abs C).symm
  simp only [dotProduct, Fin.sum_univ_three]
  simp only [r]; nlinarith

/-- inside `Ω` the potential `F` is affine and `K` is quadratic -/
theorem fields_of_vField {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty) {ν c : ℝ} (hc : c < 0)
    (h1ν : 1 - ν ≠ 0) (h12ν : 1 - 2 * ν ≠ 0) (M0 : Mat) (m0 : V)
    (hv : ∀ x ∈ Ω, vField ν c (chi Ω) x = M0 *ᵥ x + m0) :
    ∃ (p : V) (d : ℝ) (A : Mat) (b : V) (e : ℝ), (∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d) ∧
      ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0 := by
  obtain ⟨G, hG, hsub⟩ := big_ball hb
  have hEm := (EG_open G).measurableSet
  have hEb := EG_bdd hG
  have hΩm := ho.measurableSet
  have hρΩ := chi_density hΩm hb
  have hρE := chi_density hEm hEb
  have hρ := chi_density (hEm.diff hΩm) (hEb.subset sdiff_subset)
  obtain ⟨pE, AE, SE, sE, eE, h1, h2, h3⟩ := EG_fields hc hG
  let e3 : V := Pi.single 2 1
  -- the displacement of the ellipsoid is affine
  let ME : Mat := of fun j k => SE j k - (1 + (1-2*ν)) * (if 2 = j then (1 : ℝ) else 0) * pE k
  have hvE : ∀ x ∈ EG G, vField ν c (chi (EG G)) x = ME *ᵥ x + sE := by
    intro x hx; ext j
    have a := h3 x hx j
    rw [grad_split hρE, h1 x hx] at a
    have e : (ME *ᵥ x) j = (SE *ᵥ x) j - (1 + (1 - 2 * ν)) * (if 2 = j then (1 : ℝ) else 0) * (pE ⬝ᵥ x) := by
      simp only [ME, mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    rw [Pi.add_apply, e]
    unfold GeminiEshelbyV4.vField GeminiEshelbyV4.BField
    rw [h1 x hx]; linear_combination a
  obtain ⟨cF, dF, S, s, a1, a2, a3⟩ := GeminiEshelbyV4.off_affine ho hconn hne hρ
    (fun y hy => indicator_of_notMem (show y ∉ EG G \ Ω from fun h => h.2 hy) _) ν c h1ν h12ν (ME - M0) (sE - m0) (fun x hx => by
      ext j
      have := GeminiEshelbyV4.vField_sdiff hΩm hb hEm hEb hsub ν c x j
      have a := congrFun (hvE x (hsub hx)) j
      have b := congrFun (hv x hx) j
      unfold chi at a b ⊢
      rw [this, a, b, sub_mulVec]; simp only [Pi.add_apply, Pi.sub_apply]; ring)
  obtain ⟨e, he⟩ := quad_of_grad ho hconn hne a2 (g := conv (chi (EG G \ Ω)) (Pole.k c)) (s := s)
    (fun x hx j => by rw [← a3 x hx j]; exact GeminiEshelbyV4.hasDerivAt_conv_k hρ c j x)
  refine ⟨pE - cF, -dF, -(c⁻¹ • (AE - (1/2:ℝ) • S)), c⁻¹ • s, -(c⁻¹*(eE - e)), ?_, ?_⟩
  · intro x hx
    have q := conv_sdiff hΩm hb hEm hEb hsub Pole.fLI x
    rw [a1 x hx, h1 x (hsub hx)] at q
    rw [sub_dotProduct]; linarith
  · intro x hx
    have q := conv_sdiff hΩm hb hEm hEb hsub (Pole.kLI c) x
    rw [he x hx, h2 x (hsub hx)] at q
    have q' : conv (chi Ω) (Pole.k c) x = quad AE 0 eE x - quad ((1/2:ℝ) • S) s e x := by linarith
    unfold TT; rw [q', div_eq_inv_mul]
    unfold quad
    simp only [neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_dotProduct,
      zero_dotProduct, smul_eq_mul]; ring

end OpenRange
