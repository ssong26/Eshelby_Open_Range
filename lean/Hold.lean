import Nondeg
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Size and Hölder estimates for the potentials, with constants uniform in the volume and in `δ`. -/

open MeasureTheory Filter Set Matrix Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density)

theorem pow_int {q : ℝ} (hq : -3 < q) : IntegrableOn (fun z : V => ‖z‖^q) (Metric.ball (0:V) 1) := by
  have h := (integrableOn_fun_norm_addHaar (E := V) (volume : Measure V) (f := fun y : ℝ => y^q) (r := 1)).mpr ?_
  · exact h
  · have h1 : IntegrableOn (fun y : ℝ => y^(2+q)) (Ioo 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < 2+q)).1).mono_set Ioo_subset_Ioc_self
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
    rw [Real.rpow_add hy.1]; norm_num

/-- a kernel of size `‖z‖^q`, `-3 < q ≤ 0`, over a set of volume at most 2 -/
theorem set_int {q : ℝ} (hq : -3 < q) (hq0 : q ≤ 0) : ∃ C, 0 < C ∧ ∀ (S : Set V), MeasurableSet S →
    volume S ≤ 2 → ∀ x : V, IntegrableOn (fun y => ‖x - y‖^q) S ∧ ∫ y in S, ‖x - y‖^q ≤ C := by
  have hi := pow_int hq
  let I := ∫ z in Metric.ball (0:V) 1, ‖z‖^q
  have hI : 0 ≤ I := integral_nonneg fun z => by positivity
  refine ⟨I + 3, by positivity, fun S hS hv x => ?_⟩
  have hSf : volume S ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hv
  let f : V → ℝ := (Metric.ball (0:V) 1).indicator fun z => ‖z‖^q
  have hf : Integrable f := (integrable_indicator_iff measurableSet_ball).mpr hi
  have hf' := hf.comp_sub_left x
  have h1 : IntegrableOn (fun _ : V => (1:ℝ)) S := integrableOn_const hSf
  have hb : ∀ y, ‖x - y‖^q ≤ f (x - y) + 1 := by
    intro y
    by_cases h : x - y ∈ Metric.ball (0:V) 1
    · simp only [f]; rw [indicator_of_mem h]; linarith
    · simp only [f]; rw [indicator_of_notMem h, zero_add]
      rw [mem_ball_zero_iff, not_lt] at h
      exact Real.rpow_le_one_of_one_le_of_nonpos h hq0
  have hm : Measurable fun y : V => ‖x - y‖^q := by fun_prop
  have h2 : IntegrableOn (fun y => f (x - y) + 1) S := hf'.integrableOn.add h1
  have h3 : IntegrableOn (fun y => ‖x - y‖^q) S :=
    Integrable.mono' h2 hm.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hb y)
  refine ⟨h3, (setIntegral_mono h3 h2 hb).trans ?_⟩
  rw [integral_add hf'.integrableOn h1]
  have h4 : ∫ y in S, f (x - y) ≤ I := by
    refine (setIntegral_le_integral hf' (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · simp only [f]; exact indicator_nonneg (fun z _ => by positivity) _
    · rw [integral_sub_left_eq_self f, integral_indicator measurableSet_ball]
  have h5 : ∫ y in S, (1:ℝ) ≤ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hv)
  linarith

/-- the Newtonian size over a small set -/
theorem small_int : ∃ C, 0 < C ∧ ∀ (S : Set V), MeasurableSet S → ∀ ρ : ℝ, 0 < ρ → volume S ≤ ENNReal.ofReal (ρ^3) →
    ∀ x : V, IntegrableOn (fun y => 1/R (x - y)) S ∧ ∫ y in S, 1/R (x - y) ≤ C*ρ^2 := by
  have hi : IntegrableOn (fun z : V => 1/R z) (Metric.ball (0:V) 1) :=
    (invR_LI.integrableOn_isCompact (isCompact_closedBall (0:V) 1)).mono_set ball_subset_closedBall
  let I := ∫ z in Metric.ball (0:V) 1, 1/R z
  have hI : 0 ≤ I := integral_nonneg fun z => one_div_nonneg.mpr (R_nonneg z)
  refine ⟨I + 1, by positivity, fun S hS ρ hρ hv x => ?_⟩
  have hSf : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  let f : V → ℝ := (Metric.ball (0:V) ρ).indicator fun z => 1/R z
  have hf : Integrable f := (integrable_indicator_iff measurableSet_ball).mpr
    ((invR_LI.integrableOn_isCompact (isCompact_closedBall (0:V) ρ)).mono_set ball_subset_closedBall)
  have hf' := hf.comp_sub_left x
  have h1 : IntegrableOn (fun _ : V => 1/ρ) S := integrableOn_const hSf
  have hb : ∀ y, 1/R (x - y) ≤ f (x - y) + 1/ρ := by
    intro y
    by_cases h : x - y ∈ Metric.ball (0:V) ρ
    · simp only [f]; rw [indicator_of_mem h]; have : 0 < 1/ρ := by positivity
      linarith
    · simp only [f]; rw [indicator_of_notMem h, zero_add]
      rw [mem_ball_zero_iff, not_lt] at h
      exact one_div_le_one_div_of_le hρ (h.trans (norm_le_R _))
  have hm : Measurable fun y : V => 1/R (x - y) := (R_meas.comp (measurable_const.sub measurable_id)).const_div 1
  have h2 : IntegrableOn (fun y => f (x - y) + 1/ρ) S := hf'.integrableOn.add h1
  have h3 : IntegrableOn (fun y => 1/R (x - y)) S :=
    Integrable.mono' h2 hm.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (R_nonneg _))]; exact hb y)
  refine ⟨h3, (setIntegral_mono h3 h2 hb).trans ?_⟩
  rw [integral_add hf'.integrableOn h1]
  have h4 : ∫ y in S, f (x - y) ≤ I*ρ^2 := by
    refine (setIntegral_le_integral hf' (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · simp only [f]; exact indicator_nonneg (fun z _ => one_div_nonneg.mpr (R_nonneg z)) _
    · rw [integral_sub_left_eq_self f]
      have a := Measure.integral_comp_smul (volume : Measure V) f ρ
      have b : ∀ z : V, f (ρ • z) = ρ⁻¹ * (Metric.ball (0:V) 1).indicator (fun z => 1/R z) z := by
        intro z
        have : ρ • z ∈ Metric.ball (0:V) ρ ↔ z ∈ Metric.ball (0:V) 1 := by
          rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
          constructor <;> intro h <;> nlinarith
        simp only [f]
        by_cases h : z ∈ Metric.ball (0:V) 1
        · rw [indicator_of_mem h, indicator_of_mem (this.mpr h), R_smul z ρ hρ]; field_simp
        · rw [indicator_of_notMem h, indicator_of_notMem (fun hh => h (this.mp hh)), mul_zero]
      simp only [b] at a
      rw [integral_const_mul, integral_indicator measurableSet_ball] at a
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at a
      rw [abs_of_pos (by positivity)] at a
      change ρ⁻¹ * I = _ at a
      field_simp at a
      linarith
  have h5 : ∫ y in S, 1/ρ ≤ ρ^2 := by
    rw [setIntegral_const, smul_eq_mul]
    have : volume.real S ≤ ρ^3 := ENNReal.toReal_le_of_le_ofReal (by positivity) hv
    calc volume.real S * (1/ρ) ≤ ρ^3 * (1/ρ) := by gcongr
      _ = ρ^2 := by field_simp
  linarith

theorem kap_bound {δ : ℝ} (hδ : 0 ≤ δ) (z : V) : 0 ≤ kap δ z ∧ kap δ z ≤ (1+δ)*(1/R z) := by
  have hp := Real.pi_pos
  have hr := R_nonneg z
  have h1 : (z 2)^2/(R z)^2 ≤ 1 := by
    apply div_le_one_of_le₀ _ (sq_nonneg _)
    rw [← sq_abs]; gcongr; exact coord_le_R z 2
  have h2 : 0 ≤ (z 2)^2/(R z)^2 := by positivity
  have h3 : 0 ≤ δ*(1 - (z 2)^2/(R z)^2) := mul_nonneg hδ (by linarith)
  have h4 : δ*(1 - (z 2)^2/(R z)^2) ≤ δ*1 := by gcongr; linarith
  unfold kap
  refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
  have h5 : 1/(4*Real.pi*R z) ≤ 1/R z := by
    rw [one_div, one_div, mul_inv]
    apply mul_le_of_le_one_left (inv_nonneg.mpr hr)
    apply inv_le_one_of_one_le₀; have := Real.pi_gt_three; linarith
  calc _ ≤ 1/R z * (1+δ) := by gcongr; linarith
    _ = _ := by ring

/-! ### Hölder estimate -/
theorem hom_hold {g : V → ℝ} (hg : ∀ z, z ≠ 0 → ContDiffAt ℝ 1 g z)
    (hs : ∀ z : V, z ≠ 0 → ∀ t : ℝ, 0 < t → g (t • z) = (t^2)⁻¹*g z) :
    ∃ C, 0 < C ∧ ∀ a b : V, a ≠ 0 → b ≠ 0 →
      |g b - g a| ≤ C*‖b - a‖^(3/4:ℝ)*(‖a‖^(-(11/4):ℝ) + ‖b‖^(-(11/4):ℝ)) := by
  let K : Set V := closedBall 0 2 \ Metric.ball 0 (1/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hK0 : ∀ z ∈ K, z ≠ 0 := fun z hz h => hz.2 (by rw [h]; exact mem_ball_self (by norm_num))
  obtain ⟨M1, h1⟩ := hK.exists_bound_of_continuousOn (f := g) fun z hz => (hg z (hK0 z hz)).continuousAt.continuousWithinAt
  obtain ⟨M2, h2⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ g) fun z hz =>
    ((hg z (hK0 z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  let M := max (max M1 M2) 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM1 : ∀ z ∈ K, |g z| ≤ M := fun z hz => (h1 z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM2 : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ M := fun z hz => (h2 z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
  have unit : ∀ z : V, z ≠ 0 → |g z| ≤ M*(‖z‖^2)⁻¹ := by
    intro z hz
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h3 := hs (‖z‖⁻¹ • z) (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) ‖z‖ hn
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h3
    rw [h3, abs_mul, abs_of_pos (by positivity), mul_comm]
    gcongr
    apply hM1
    constructor
    · rw [mem_closedBall_zero_iff, hu]; norm_num
    · rw [mem_ball_zero_iff, hu]; norm_num
  -- crude estimate
  have crude : ∀ z : V, z ≠ 0 → ∀ h : ℝ, ‖z‖ ≤ 3*h → |g z| ≤ 3*M*h^(3/4:ℝ)*‖z‖^(-(11/4):ℝ) := by
    intro z hz h hh
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hh0 : 0 < h := by linarith
    refine (unit z hz).trans ?_
    have e1 : (‖z‖^2)⁻¹ = ‖z‖^(3/4:ℝ)*‖z‖^(-(11/4):ℝ) := by
      rw [← Real.rpow_add hn, ← Real.rpow_natCast, ← Real.rpow_neg hn.le]; norm_num
    have e2 : ‖z‖^(3/4:ℝ) ≤ 3*h^(3/4:ℝ) := by
      calc ‖z‖^(3/4:ℝ) ≤ (3*h)^(3/4:ℝ) := by gcongr
        _ = 3^(3/4:ℝ)*h^(3/4:ℝ) := Real.mul_rpow (by norm_num) hh0.le
        _ ≤ 3^(1:ℝ)*h^(3/4:ℝ) := by gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_one]
    rw [e1]
    calc M*(‖z‖^(3/4:ℝ)*‖z‖^(-(11/4):ℝ)) ≤ M*(3*h^(3/4:ℝ)*‖z‖^(-(11/4):ℝ)) := by gcongr
      _ = _ := by ring
  refine ⟨3*M, by positivity, fun a b ha hb => ?_⟩
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rcases le_or_gt (‖b - a‖) (‖a‖/2) with h | h
  · -- near
    let s := ‖a‖
    let a' := s⁻¹ • a
    let b' := s⁻¹ • b
    have ha' : ‖a'‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
    have hd : ‖b' - a'‖ = s⁻¹*‖b - a‖ := by
      rw [← smul_sub, norm_smul, norm_inv, norm_norm]
    have hd2 : ‖b' - a'‖ ≤ 1/2 := by
      rw [hd, inv_mul_le_iff₀ hna]; linarith
    have hsub : closedBall a' (1/2) ⊆ K := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have t1 := norm_sub_norm_le z a'
      have t2 := norm_sub_norm_le a' z
      rw [norm_sub_rev] at t2
      constructor
      · rw [mem_closedBall_zero_iff]; linarith
      · rw [mem_ball_zero_iff, not_lt]; linarith
    have hmv := (convex_closedBall a' (1/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := M)
      (fun z hz => (hg z (hK0 z (hsub hz))).differentiableAt (by norm_num)) (fun z hz => hM2 z (hsub hz))
      (mem_closedBall_self (by norm_num)) (show b' ∈ closedBall a' (1/2) from by rw [mem_closedBall_iff_norm]; exact hd2)
    have ea : g a = (s^2)⁻¹*g a' := by
      rw [← hs a' (norm_ne_zero_iff.mp (by rw [ha']; norm_num)) s hna, smul_smul, mul_inv_cancel₀ hna.ne', one_smul]
    have hb' : b' ≠ 0 := smul_ne_zero (inv_ne_zero hna.ne') hb
    have eb : g b = (s^2)⁻¹*g b' := by
      rw [← hs b' hb' s hna, smul_smul, mul_inv_cancel₀ hna.ne', one_smul]
    rw [ea, eb, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs] at hmv
    have h5 : ‖b' - a'‖ ≤ ‖b' - a'‖^(3/4:ℝ) := by
      calc ‖b' - a'‖ = ‖b' - a'‖^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (by linarith) (by norm_num) (by norm_num)
    have h6 : ‖b' - a'‖^(3/4:ℝ) = s^(-(3/4):ℝ)*‖b - a‖^(3/4:ℝ) := by
      rw [hd, Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hna.le, Real.rpow_neg hna.le]
    have h7 : (s^2)⁻¹*s^(-(3/4):ℝ) = s^(-(11/4):ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hna.le, ← Real.rpow_add hna]; norm_num; rfl
    calc (s^2)⁻¹*|g b' - g a'| ≤ (s^2)⁻¹*(M*(s^(-(3/4):ℝ)*‖b - a‖^(3/4:ℝ))) := by
          rw [← h6]; gcongr; exact hmv.trans (by gcongr)
      _ = M*‖b - a‖^(3/4:ℝ)*((s^2)⁻¹*s^(-(3/4):ℝ)) := by ring
      _ = M*‖b - a‖^(3/4:ℝ)*(s^(-(11/4):ℝ) + 0) := by rw [h7, add_zero]
      _ ≤ _ := by
          have hX : 0 ≤ ‖b - a‖^(3/4:ℝ) := by positivity
          have hZ : 0 ≤ ‖b‖^(-(11/4):ℝ) := by positivity
          have h8 : M*‖b - a‖^(3/4:ℝ) ≤ 3*M*‖b - a‖^(3/4:ℝ) := by nlinarith [mul_nonneg hM.le hX]
          exact mul_le_mul h8 (by gcongr) (by positivity) (by positivity)
  · have h1 := crude a ha ‖b - a‖ (by linarith)
    have h2 := crude b hb ‖b - a‖ (by
      have := norm_add_le (b - a) a; rw [sub_add_cancel] at this; linarith)
    calc |g b - g a| ≤ |g b| + |g a| := abs_sub _ _
      _ ≤ _ := by rw [mul_add]; linarith

def k0 (j : Fin 3) (z : V) : ℝ := z j/(R z)^3
def k1 (j : Fin 3) (z : V) : ℝ := z j*(z 2)^2/(R z)^5

theorem R_cd {z : V} (hz : z ≠ 0) : ContDiffAt ℝ 1 R z := by
  have hr := Pole.rpos hz
  have h1 : ContDiffAt ℝ 1 (fun z : V => ∑ i, (z i)^2) z := by
    refine ContDiffAt.sum fun i _ => ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt).pow 2
  have h2 : (∑ i, (z i)^2) ≠ 0 := by
    intro h; have := sq_eq z; rw [show sq z = ∑ i, (z i)^2 from rfl, h] at this; nlinarith
  exact h1.sqrt h2

theorem c_cd (j : Fin 3) (z : V) : ContDiffAt ℝ 1 (fun z : V => z j) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.contDiffAt

theorem ker_hold : ∃ C, 0 < C ∧ ∀ j, ∀ a b : V, a ≠ 0 → b ≠ 0 →
    |k0 j b - k0 j a| ≤ C*‖b - a‖^(3/4:ℝ)*(‖a‖^(-(11/4):ℝ) + ‖b‖^(-(11/4):ℝ)) ∧
    |k1 j b - k1 j a| ≤ C*‖b - a‖^(3/4:ℝ)*(‖a‖^(-(11/4):ℝ) + ‖b‖^(-(11/4):ℝ)) := by
  have h0 : ∀ j, ∃ C, 0 < C ∧ ∀ a b : V, a ≠ 0 → b ≠ 0 →
      |k0 j b - k0 j a| ≤ C*‖b - a‖^(3/4:ℝ)*(‖a‖^(-(11/4):ℝ) + ‖b‖^(-(11/4):ℝ)) := fun j =>
    hom_hold (fun z hz => (c_cd j z).div ((R_cd hz).pow 3) (pow_ne_zero 3 (Pole.rpos hz).ne'))
      (fun z hz t ht => by
        have := Pole.rpos hz
        unfold k0; rw [R_smul z t ht]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp)
  have h1 : ∀ j, ∃ C, 0 < C ∧ ∀ a b : V, a ≠ 0 → b ≠ 0 →
      |k1 j b - k1 j a| ≤ C*‖b - a‖^(3/4:ℝ)*(‖a‖^(-(11/4):ℝ) + ‖b‖^(-(11/4):ℝ)) := fun j =>
    hom_hold (fun z hz => ((c_cd j z).mul ((c_cd 2 z).pow 2)).div ((R_cd hz).pow 5) (pow_ne_zero 5 (Pole.rpos hz).ne'))
      (fun z hz t ht => by
        have := Pole.rpos hz
        unfold k1; rw [R_smul z t ht]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp)
  choose C0 p0 q0 using h0
  choose C1 p1 q1 using h1
  refine ⟨∑ j, (C0 j + C1 j), Finset.sum_pos (fun j _ => add_pos (p0 j) (p1 j)) ⟨0, Finset.mem_univ 0⟩, fun j a b ha hb => ?_⟩
  have hj : C0 j + C1 j ≤ ∑ j, (C0 j + C1 j) :=
    Finset.single_le_sum (f := fun j => C0 j + C1 j) (fun i _ => (add_pos (p0 i) (p1 i)).le) (Finset.mem_univ j)
  have := p0 j; have := p1 j
  constructor
  · refine (q0 j a b ha hb).trans ?_
    gcongr; linarith
  · refine (q1 j a b ha hb).trans ?_
    gcongr; linarith

/-- derivative of `T` in terms of the two kernels -/
theorem grad_ker {c : ℝ} (hc : c ≠ 0) (j : Fin 3) (z : V) : Pole.grad c j z / c =
    (1/(4*Real.pi)) * (-k0 j z - (-1/(2*c))*(k0 j z - 3*k1 j z + 2*(if 2 = j then 1 else 0)*k0 2 z)) := by
  have hp := Real.pi_pos
  unfold Pole.grad Pole.b Pole.f k0 k1
  rcases eq_or_ne (R z) 0 with h | h
  · simp [h]
  · field_simp; ring

/-- `|∂_j Tχ(x) - ∂_j Tχ(y)| ≤ C ‖x-y‖^{3/4}` if the volume is at most 2 -/
theorem grad_hold (δ0 : ℝ) : ∃ C, 0 < C ∧ ∀ c : ℝ, c < 0 → -1/(2*c) ≤ δ0 → ∀ (Ω : Set V), MeasurableSet Ω →
    Bornology.IsBounded Ω → volume Ω ≤ 2 → ∀ j x y,
    |conv (chi Ω) (Pole.grad c j) x / c - conv (chi Ω) (Pole.grad c j) y / c| ≤ C*‖x - y‖^(3/4:ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := ker_hold
  obtain ⟨C2, hC2, h2⟩ := set_int (q := -(11/4)) (by norm_num) (by norm_num)
  have hp := Real.pi_pos
  refine ⟨(1 + abs δ0 * 6)*C1*(2*C2), by positivity, fun c hc hδ Ω hm hb hv j x y => ?_⟩
  have hd0 : 0 ≤ -1/(2*c) := div_nonneg_of_nonpos (by norm_num) (by linarith)
  have hd1 : -1/(2*c) ≤ |δ0| := hδ.trans (le_abs_self _)
  generalize hδd : -1/(2*c) = δ at hd0 hd1
  have hρ := chi_density hm hb
  have e : ∀ x, conv (chi Ω) (Pole.grad c j) x / c = ∫ y in Ω, Pole.grad c j (x - y)/c := by
    intro x; rw [← chi_int hm]; unfold Pole.conv; rw [← integral_div]; congr 1; ext y; ring
  have i : ∀ x, IntegrableOn (fun y => Pole.grad c j (x - y)/c) Ω := by
    intro x
    have a := ((Pole.absolute hρ (Pole.gradLI c j) x).div_const c).integrableOn (s := Ω)
    refine (integrableOn_congr_fun (fun y hy => ?_) hm).mp a
    simp [chi, hy]
  obtain ⟨ix, bx⟩ := h2 Ω hm hv x
  obtain ⟨iy, bY⟩ := h2 Ω hm hv y
  rw [e, e, ← integral_sub (i x) (i y)]
  let Q := (1 + abs δ0 * 6)*C1*‖x - y‖^(3/4:ℝ)
  have hQ : 0 ≤ Q := by positivity
  have hbd := norm_integral_le_of_norm_le (f := fun z => Pole.grad c j (x - z)/c - Pole.grad c j (y - z)/c)
    (g := fun z => Q*(‖x - z‖^(-(11/4):ℝ) + ‖y - z‖^(-(11/4):ℝ))) ((ix.add iy).const_mul Q) (by
      filter_upwards [ae_restrict_of_ae ((volume : Measure V).ae_ne x), ae_restrict_of_ae ((volume : Measure V).ae_ne y)] with z hx hy
      have a := h1 j (y - z) (x - z) (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hx.symm)
      have a2 := (h1 2 (y - z) (x - z) (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hx.symm)).1
      rw [sub_sub_sub_cancel_right] at a a2
      rw [grad_ker hc.ne, grad_ker hc.ne, hδd]
      let N := C1*‖x - y‖^(3/4:ℝ)*(‖y - z‖^(-(11/4):ℝ) + ‖x - z‖^(-(11/4):ℝ))
      have hN : 0 ≤ N := by positivity
      have a0 : |k0 j (x-z) - k0 j (y-z)| ≤ N := a.1
      have a1 : |k1 j (x-z) - k1 j (y-z)| ≤ N := a.2
      have a2 : |k0 2 (x-z) - k0 2 (y-z)| ≤ N := a2
      let D := (k0 j (x-z) - k0 j (y-z)) - 3*(k1 j (x-z) - k1 j (y-z)) + 2*(if 2 = j then 1 else 0)*(k0 2 (x-z) - k0 2 (y-z))
      have hD : |D| ≤ 6*N := by
        have b0 := abs_le.mp a0; have b1 := abs_le.mp a1; have b2 := abs_le.mp a2
        simp only [D]
        split_ifs
        · rw [abs_le]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]
        · rw [abs_le]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]
      have e1 : (1/(4*Real.pi)) * (-k0 j (x-z) - δ*(k0 j (x-z) - 3*k1 j (x-z) + 2*(if 2 = j then 1 else 0)*k0 2 (x-z))) -
          (1/(4*Real.pi)) * (-k0 j (y-z) - δ*(k0 j (y-z) - 3*k1 j (y-z) + 2*(if 2 = j then 1 else 0)*k0 2 (y-z))) =
          (1/(4*Real.pi)) * (-(k0 j (x-z) - k0 j (y-z)) - δ*D) := by simp only [D]; ring
      rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have h4 : 1/(4*Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]; have := Real.pi_gt_three; linarith
      have h5 : |-(k0 j (x-z) - k0 j (y-z)) - δ*D| ≤ N + |δ0| * (6*N) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_nonneg hd0]
        gcongr
      calc _ ≤ 1*(N + |δ0| * (6*N)) := by gcongr
        _ = _ := by simp only [N, Q]; ring)
  rw [integral_const_mul, integral_add ix iy] at hbd
  rw [Real.norm_eq_abs] at hbd
  refine hbd.trans ?_
  calc Q*((∫ y in Ω, ‖x - y‖^(-(11/4):ℝ)) + ∫ z in Ω, ‖y - z‖^(-(11/4):ℝ)) ≤ Q*(C2+C2) := by gcongr
    _ = _ := by simp only [Q]; ring

end OpenRange
