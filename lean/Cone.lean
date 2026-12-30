import Kernels
import John
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi

/-! Volumes of cones and bands, and the integral of a truncated inverse square over a cone. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal Pointwise
noncomputable section
namespace OpenRange
abbrev V := JohnV4.V
open Pole (R)

theorem R_sq (z : V) : (R z)^2 = z 0^2 + z 1^2 + z 2^2 := by
  unfold R
  rw [Real.sq_sqrt (by positivity), Fin.sum_univ_three]

theorem R_nonneg (z : V) : 0 ≤ R z := Real.sqrt_nonneg _

theorem R_neg (z : V) : R (-z) = R z := by simp [R]

theorem R_meas : Measurable R := Pole.Rc.measurable

/-! ### Planar discs -/
theorem disc_open (γ : ℝ) : volume {w : Fin 2 → ℝ | w 0^2 + w 1^2 < γ} = ENNReal.ofReal (Real.pi*γ) := by
  rcases le_or_gt γ 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos (by nlinarith [Real.pi_pos])]
    refine (congrArg volume (eq_empty_iff_forall_notMem.mpr fun w hw => ?_)).trans measure_empty
    have hw' : w 0^2 + w 1^2 < γ := hw
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · have e := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_equiv
      (f := MeasurableEquiv.toLp 2 (Fin 2 → ℝ) |>.symm) {w : Fin 2 → ℝ | w 0^2 + w 1^2 < γ}
    rw [← e]
    have hs : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' {w : Fin 2 → ℝ | w 0^2 + w 1^2 < γ} =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt γ) := by
      ext w
      simp only [mem_preimage, mem_ofPred_eq, mem_ball_zero_iff, EuclideanSpace.norm_eq,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_lt_sqrt_iff (by positivity)]
      rfl
    rw [hs, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt h.le, mul_comm]
    rw [← ENNReal.ofReal_mul (by positivity)]

theorem disc_closed (γ : ℝ) :
    volume {w : Fin 2 → ℝ | w 0^2 + w 1^2 ≤ γ} = ENNReal.ofReal (Real.pi*γ) := by
  apply le_antisymm
  · have ht : Tendsto (fun e : ℝ => ENNReal.ofReal (Real.pi*(γ+e))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.pi*γ))) := by
      have : Continuous (fun e : ℝ => ENNReal.ofReal (Real.pi*(γ+e))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h2
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [← disc_open]
    apply measure_mono
    intro w hw
    simp only [mem_ofPred_eq] at hw ⊢
    have : 0 < e := he
    linarith
  · rw [← disc_open]
    exact measure_mono fun w hw => by
      have hw' : w 0^2 + w 1^2 < γ := hw
      exact hw'.le

theorem annulus (α γ : ℝ) (h : 0 ≤ α) :
    volume {w : Fin 2 → ℝ | α < w 0^2 + w 1^2 ∧ w 0^2 + w 1^2 < γ} =
      ENNReal.ofReal (Real.pi*(γ-α)) := by
  rcases le_or_gt γ α with hh | hh
  · rw [ENNReal.ofReal_of_nonpos (by nlinarith [Real.pi_pos])]
    refine (congrArg volume (eq_empty_iff_forall_notMem.mpr fun w hw => ?_)).trans measure_empty
    have hw' : α < w 0^2 + w 1^2 ∧ w 0^2 + w 1^2 < γ := hw
    linarith [hw'.1, hw'.2]
  · have hs : {w : Fin 2 → ℝ | α < w 0^2 + w 1^2 ∧ w 0^2 + w 1^2 < γ} =
        {w : Fin 2 → ℝ | w 0^2 + w 1^2 < γ} \ {w : Fin 2 → ℝ | w 0^2 + w 1^2 ≤ α} := by
      ext w; simp [and_comm]
    have hm : MeasurableSet {w : Fin 2 → ℝ | w 0^2 + w 1^2 ≤ α} := by
      apply measurableSet_le <;> fun_prop
    have hsub : {w : Fin 2 → ℝ | w 0^2 + w 1^2 ≤ α} ⊆ {w : Fin 2 → ℝ | w 0^2 + w 1^2 < γ} := by
      intro w hw
      have hw' : w 0^2 + w 1^2 ≤ α := hw
      exact lt_of_le_of_lt hw' hh
    rw [hs, measure_sdiff hsub hm.nullMeasurableSet
      (by rw [disc_closed]; exact ENNReal.ofReal_ne_top), disc_open, disc_closed,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring

/-- The band `|z₃| < u |z|` in the unit ball has volume `4πu/3`. -/
theorem band (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) :
    volume {z : V | R z < 1 ∧ (z 2)^2 < u^2*(R z)^2} = ENNReal.ofReal (4*Real.pi/3*u) := by
  let T : Set (ℝ × (Fin 2 → ℝ)) := {q | q.2 0^2 + q.2 1^2 + q.1^2 < 1 ∧
    q.1^2 < u^2*(q.2 0^2 + q.2 1^2 + q.1^2)}
  have hT : MeasurableSet T := by
    have a : MeasurableSet {q : ℝ × (Fin 2 → ℝ) | q.2 0^2 + q.2 1^2 + q.1^2 < 1} := by
      apply measurableSet_lt <;> fun_prop
    have b : MeasurableSet {q : ℝ × (Fin 2 → ℝ) |
        q.1^2 < u^2*(q.2 0^2 + q.2 1^2 + q.1^2)} := by
      apply measurableSet_lt <;> fun_prop
    exact a.inter b
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hs : {z : V | R z < 1 ∧ (z 2)^2 < u^2*(R z)^2} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ⁻¹' T := by
    ext z
    have hr : R z < 1 ↔ (R z)^2 < 1 := by
      rw [sq_lt_one_iff₀ (R_nonneg z)]
    simp only [mem_ofPred_eq, mem_preimage, T, hr, R_sq]
    rfl
  have key : volume T = ENNReal.ofReal (4*Real.pi/3*u) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hT]
    have hsl (t : ℝ) : volume (Prod.mk t ⁻¹' T) = ENNReal.ofReal (Real.pi*(1-t^2/u^2)) := by
      have ha : 0 ≤ t^2*(1/u^2-1) := by
        apply mul_nonneg (sq_nonneg _)
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        nlinarith
      have := annulus (t^2*(1/u^2-1)) (1-t^2) ha
      rw [show Real.pi*(1-t^2-t^2*(1/u^2-1)) = Real.pi*(1-t^2/u^2) by ring] at this
      rw [← this]
      congr 1
      ext w
      simp only [T, mem_preimage, mem_ofPred_eq]
      have e : t^2 < u^2*(w 0^2+w 1^2+t^2) ↔ t^2*(1/u^2-1) < w 0^2+w 1^2 := by
        rw [← div_lt_iff₀' (by positivity)]
        constructor <;> intro h <;> [skip; skip] <;>
          · have : t^2/u^2 = t^2*(1/u^2) := by ring
            nlinarith
      rw [e]
      constructor
      · rintro ⟨a,b⟩; exact ⟨b, by linarith⟩
      · rintro ⟨a,b⟩; exact ⟨by linarith, a⟩
    simp_rw [hsl]
    have hz : ∀ t ∉ Icc (-u) u, ENNReal.ofReal (Real.pi*(1-t^2/u^2)) = 0 := by
      intro t ht
      apply ENNReal.ofReal_of_nonpos
      have : u^2 ≤ t^2 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h <;> nlinarith
      have : 1 ≤ t^2/u^2 := (one_le_div (by positivity)).mpr this
      nlinarith [Real.pi_pos]
    rw [← setLIntegral_eq_of_support_subset (s := Icc (-u) u) (by
      intro t ht; by_contra h; exact ht (hz t h)),
      ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp)
        ((by fun_prop : Continuous fun t : ℝ => t^2/u^2).intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
      field_simp
      norm_num
      ring
    · exact (by fun_prop : Continuous fun t : ℝ => Real.pi*(1-t^2/u^2)).continuousOn.integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have : t^2 ≤ u^2 := by nlinarith [ht.1, ht.2]
      have : t^2/u^2 ≤ 1 := (div_le_one (by positivity)).mpr this
      have : 0 ≤ 1 - t^2/u^2 := by linarith
      exact mul_nonneg Real.pi_pos.le this
  rw [hs, hp.measure_preimage hT.nullMeasurableSet, key]

/-- The unit ball. -/
theorem ball : volume {z : V | R z < 1} = ENNReal.ofReal (4*Real.pi/3) := by
  have hz : volume {z : V | z 0 = 0 ∧ z 1 = 0} = 0 := by
    have : volume {z : V | z 0 = 0} = 0 := by
      have := Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
      simpa [volume_pi] using this
    exact measure_mono_null (fun z hz => hz.1) this
  have h := band 1 one_pos le_rfl
  rw [mul_one] at h
  rw [← h]
  apply measure_congr
  have : ∀ᵐ z : V, ¬ (z 0 = 0 ∧ z 1 = 0) := by
    rw [ae_iff]; simpa using hz
  filter_upwards [this] with z hn
  have hp : (z 2)^2 < 1^2*(R z)^2 := by
    rw [R_sq]
    by_contra hc
    exact hn ⟨by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)],
      by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]⟩
  constructor
  · intro a; exact ⟨a, hp⟩
  · intro a; exact a.1

/-- The double cone about the third axis: `1 - z₃²/|z|² < 2δ`. -/
theorem cap (δ : ℝ) (h0 : 0 < δ) :
    volume ({z : V | 1 - (z 2)^2/(R z)^2 < 2*δ} ∩ {z | R z < 1}) ≤
      ENNReal.ofReal (2*(4*Real.pi/3*δ)) := by
  rcases le_or_gt (1/2) δ with h | h
  · refine (measure_mono inter_subset_right).trans ?_
    rw [ball]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.pi_pos]
  · let u := Real.sqrt (1-2*δ)
    have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hu2 : u^2 = 1-2*δ := Real.sq_sqrt (by linarith)
    have hu1 : u ≤ 1 := by nlinarith
    have hu3 : 1-2*δ ≤ u := by nlinarith
    let S : Set V := {z : V | R z < 1 ∧ (z 2)^2 < u^2*(R z)^2}
    have hSm : MeasurableSet S := by
      have := R_meas
      have a : MeasurableSet {z : V | R z < 1} := measurableSet_lt R_meas measurable_const
      have b : MeasurableSet {z : V | (z 2)^2 < u^2*(R z)^2} := by
        apply measurableSet_lt <;> fun_prop
      exact a.inter b
    have hsub : {z : V | 1 - (z 2)^2/(R z)^2 < 2*δ} ∩ {z | R z < 1} ⊆ {z : V | R z < 1} \ S := by
      rintro z ⟨h1, h2⟩
      refine ⟨h2, fun h3 => ?_⟩
      have h1' : 1 - (z 2)^2/(R z)^2 < 2*δ := h1
      have h3' : (z 2)^2 < u^2*(R z)^2 := h3.2
      have hR : 0 < (R z)^2 := by
        rcases (sq_nonneg (R z)).lt_or_eq with h | h
        · exact h
        · rw [← h] at h3'; nlinarith [sq_nonneg (z 2)]
      have := (div_lt_iff₀ hR).mpr h3'
      linarith
    refine (measure_mono hsub).trans ?_
    have hSs : S ⊆ {z : V | R z < 1} := by
      intro z hz
      have hz' : R z < 1 ∧ (z 2)^2 < u^2*(R z)^2 := hz
      exact hz'.1
    rw [measure_sdiff hSs hSm.nullMeasurableSet
      (by rw [band u hu0 hu1]; exact ENNReal.ofReal_ne_top), ball, band u hu0 hu1,
      ← ENNReal.ofReal_sub _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.pi_pos]

/-- The band about the plane `z₃ = 0`: `z₃²/|z|² < 2δ`. -/
theorem band' (δ : ℝ) (h0 : 0 < δ) :
    volume ({z : V | (z 2)^2/(R z)^2 < 2*δ} ∩ {z | R z < 1}) ≤
      ENNReal.ofReal (2*(2*Real.pi/3*Real.sqrt (2*δ))) := by
  let u := Real.sqrt (2*δ)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu2 : u^2 = 2*δ := Real.sq_sqrt (by linarith)
  rcases le_or_gt u 1 with h | h
  · have hz : ∀ᵐ z : V, z 0 ≠ 0 := by
      rw [ae_iff]
      have := Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
      simpa [volume_pi] using this
    have : volume ({z : V | (z 2)^2/(R z)^2 < 2*δ} ∩ {z | R z < 1}) ≤
        volume {z : V | R z < 1 ∧ (z 2)^2 < u^2*(R z)^2} := by
      apply measure_mono_ae
      filter_upwards [hz] with z hz h1
      have h1' : (z 2)^2/(R z)^2 < 2*δ := h1.1
      have hR : 0 < (R z)^2 := by rw [R_sq]; positivity
      refine ⟨h1.2, ?_⟩
      rw [hu2]
      exact (div_lt_iff₀ hR).mp h1'
    refine this.trans ?_
    rw [band u hu0 h]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq; simp only [u]; ring
  · refine (measure_mono inter_subset_right).trans ?_
    rw [ball]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ 2*(2*Real.pi/3*u)
    nlinarith [Real.pi_pos]

theorem R_smul (z : V) (r : ℝ) (h : 0 < r) : R (r • z) = r * R z := Pole.rs z r h

/-- Scaling of a cone. -/
theorem cone_scale {K : Set V} (hK : ∀ r : ℝ, 0 < r → ∀ z, z ∈ K ↔ r • z ∈ K) (r : ℝ) (hr : 0 < r) :
    volume (K ∩ {z | R z < r}) = ENNReal.ofReal (r^3) * volume (K ∩ {z | R z < 1}) := by
  have hs : K ∩ {z | R z < r} = r • (K ∩ {z | R z < 1}) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [mem_inter_iff, mem_ofPred_eq, R_smul z r⁻¹ (inv_pos.mpr hr)]
    rw [← hK r⁻¹ (inv_pos.mpr hr) z, inv_mul_lt_iff₀ hr, mul_one]
  rw [hs, Measure.addHaar_smul]
  simp [abs_of_pos hr]

theorem tail_integral (B : ℝ) (hB : 0 < B) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((Real.sqrt (t+B))⁻¹^3) = ENNReal.ofReal (2/Real.sqrt B) := by
  let F : ℝ → ℝ := fun t => -2*(Real.sqrt (t+B))⁻¹
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt F ((Real.sqrt (t+B))⁻¹^3) t := by
    intro t ht
    have hp : 0 < t+B := by have : 0 ≤ t := ht; linarith
    have hs := Real.sqrt_pos.mpr hp
    have h1 : HasDerivAt (fun t : ℝ => t+B) 1 t := (hasDerivAt_id t).add_const B
    have h2 := ((h1.sqrt hp.ne').inv hs.ne').const_mul (-2)
    convert h2 using 1
    field_simp
  have hl : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.sqrt (t+B)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa [F] using h1.inv_tendsto_atTop.const_mul (-2)
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ (Real.sqrt (t+B))⁻¹^3 := fun t _ => by positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hn hl
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hn t ht), he]
  congr 1
  simp [F, div_eq_mul_inv]

/-- The truncated inverse square over a cone, by the layer-cake formula. -/
theorem coneInt {K : Set V}
    (hK : ∀ r : ℝ, 0 < r → ∀ z, z ∈ K ↔ r • z ∈ K) {κ A B : ℝ} (hκ : 0 ≤ κ)
    (hA : 0 < A) (hB : 0 < B) (hv : volume (K ∩ {z | R z < 1}) ≤ ENNReal.ofReal κ) :
    ∫⁻ z in K, ENNReal.ofReal (max (A/(R z)^2 - B) 0) ≤
      ENNReal.ofReal (2*κ*(Real.sqrt A)^3/Real.sqrt B) := by
  have hfm : Measurable fun z : V => max (A/(R z)^2 - B) 0 := by
    have := R_meas; fun_prop
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict K)
    (f := fun z : V => max (A/(R z)^2 - B) 0) (Eventually.of_forall fun z => le_max_right _ _)
    hfm.aemeasurable]
  have hb : ∀ t ∈ Ioi (0:ℝ), (volume.restrict K) {z | t < max (A/(R z)^2 - B) 0} ≤
      ENNReal.ofReal (κ*(Real.sqrt A)^3) * ENNReal.ofReal ((Real.sqrt (t+B))⁻¹^3) := by
    intro t ht
    have ht' : 0 < t := ht
    have htB : 0 < t+B := by linarith
    let r := Real.sqrt A * (Real.sqrt (t+B))⁻¹
    have hr : 0 < r := by positivity
    have hr2 : r^2 = A/(t+B) := by
      simp only [r]
      rw [mul_pow, inv_pow, Real.sq_sqrt hA.le, Real.sq_sqrt htB.le, div_eq_mul_inv]
    have hsub : {z : V | t < max (A/(R z)^2 - B) 0} ⊆ {z | R z < r} := by
      intro z hz
      have h1 : t < A/(R z)^2 - B := by
        rcases lt_max_iff.mp (show t < max (A/(R z)^2 - B) 0 from hz) with h | h
        · exact h
        · exact absurd h (by linarith)
      have hR : 0 < (R z)^2 := by
        rcases (sq_nonneg (R z)).lt_or_eq with h | h
        · exact h
        · rw [← h, div_zero] at h1; linarith
      have h2 : t+B < A/(R z)^2 := by linarith
      have h3 : (R z)^2 < r^2 := by
        rw [hr2, lt_div_iff₀ htB]
        have := (lt_div_iff₀ hR).mp h2
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hr.le h3
    calc (volume.restrict K) {z | t < max (A/(R z)^2 - B) 0}
        ≤ (volume.restrict K) {z | R z < r} := measure_mono hsub
      _ = volume (K ∩ {z | R z < r}) := by
          rw [Measure.restrict_apply (measurableSet_lt R_meas measurable_const), inter_comm]
      _ = ENNReal.ofReal (r^3) * volume (K ∩ {z | R z < 1}) := cone_scale hK r hr
      _ ≤ ENNReal.ofReal (r^3) * ENNReal.ofReal κ := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [r]; ring
  refine (setLIntegral_mono' measurableSet_Ioi hb).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tail_integral B hB,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq; ring

end OpenRange
