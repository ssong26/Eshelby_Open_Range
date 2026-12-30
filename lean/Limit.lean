import Grad
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Scaling of the system, and compactness of equi-Lipschitz sequences along an ultrafilter. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

theorem scale_set (Ω : Set V) (hΩ : MeasurableSet Ω) (φ : V → ℝ) (y : V) {r : ℝ} (hr : 0 < r) :
    ∫ z in Ω, φ (r⁻¹ • (z - y)) = r^3 * ∫ X in {X | y + r • X ∈ Ω}, φ X := by
  have hm : MeasurableSet {X : V | y + r • X ∈ Ω} :=
    hΩ.preimage (measurable_const.add (measurable_id.const_smul r))
  rw [← integral_indicator hΩ, ← integral_indicator hm]
  have h := scale_int ({X | y + r • X ∈ Ω}.indicator φ) y hr
  rw [← h, integral_const_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  congr 1; ext z
  have e : y + r • r⁻¹ • (z - y) = z := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  by_cases hz : z ∈ Ω
  · rw [indicator_of_mem hz, indicator_of_mem (show r⁻¹ • (z-y) ∈ {X | y + r • X ∈ Ω} by
      change y + r • r⁻¹ • (z - y) ∈ Ω; rwa [e])]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show r⁻¹ • (z-y) ∉ {X | y + r • X ∈ Ω} by
      change ¬ (y + r • r⁻¹ • (z - y) ∈ Ω); rwa [e])]

theorem Sys.scale {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (y : V) {r : ℝ} (hr : 0 < r) :
    Sys {X | y + r • X ∈ Ω} (fun X => r⁻¹ * w (y + r • X)) where
  meas := H.meas.preimage (measurable_const.add (measurable_id.const_smul r))
  cont := by have := H.cont; fun_prop
  zero X hX := by rw [H.zero _ hX, mul_zero]
  eqn φ hφ := by
    have h := H.eqn _ (hφ.tr hr.ne' y)
    simp only [el_tr hφ, pd_tr hφ.smooth] at h
    have h1 : ∫ z, w z * (r⁻¹^2 * tr (El 1 φ) r y z) =
        r^2 * ∫ X, r⁻¹ * w (y + r • X) * El 1 φ X := by
      have := scale_int (fun X => r⁻¹ * w (y + r • X) * El 1 φ X) y hr
      rw [← this, ← integral_const_mul]
      congr 1; ext z
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      unfold tr; field_simp
    have h2 : ∫ z in Ω, r⁻¹ * tr (pd 2 φ) r y z =
        r^2 * ∫ X in {X | y + r • X ∈ Ω}, pd 2 φ X := by
      rw [integral_const_mul]
      have := scale_set Ω H.meas (pd 2 φ) y hr
      unfold tr
      rw [this]; field_simp
    rw [h1, h2, ← mul_neg] at h
    exact mul_left_cancel₀ (by positivity) h

/-- compactness -/
theorem compact_limit {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (F : Ultrafilter ℕ)
    (u : ℕ → E → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hu : ∀ R : ℝ, ∀ᶠ j in F, ∀ X X', ‖X‖ ≤ R → ‖X'‖ ≤ R → |u j X - u j X'| ≤ L * ‖X - X'‖)
    (h0 : ∀ᶠ j in F, u j 0 = 0) :
    ∃ f : E → ℝ, (∀ X X', |f X - f X'| ≤ L * ‖X - X'‖) ∧
      ∀ R ε : ℝ, 0 < ε → ∀ᶠ j in F, ∀ X, ‖X‖ ≤ R → |u j X - f X| ≤ ε := by
  have hp : ∀ X, ∃ l, Tendsto (fun j => u j X) F (𝓝 l) := by
    intro X
    have hb : ∀ᶠ j in F, u j X ∈ Icc (-(L*‖X‖)) (L*‖X‖) := by
      filter_upwards [hu ‖X‖, h0] with j h1 h2
      have := h1 X 0 le_rfl (by simp)
      rw [h2, sub_zero, sub_zero] at this
      exact abs_le.mp this
    obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -(L*‖X‖)) (b := L*‖X‖)).ultrafilter_le_nhds
      (F.map fun j => u j X) (by rw [Filter.le_principal_iff]; exact hb)
    exact ⟨l, hl⟩
  choose f hf using hp
  have hfl : ∀ X X', |f X - f X'| ≤ L * ‖X - X'‖ := by
    intro X X'
    refine le_of_tendsto ((hf X).sub (hf X')).abs ?_
    filter_upwards [hu (max ‖X‖ ‖X'‖)] with j h
    exact h X X' (le_max_left _ _) (le_max_right _ _)
  refine ⟨f, hfl, fun R ε hε => ?_⟩
  let e := ε/(3*(L+1))
  have he : 0 < e := by positivity
  obtain ⟨t, ht, htf, hc⟩ := (isCompact_closedBall (0:E) R).finite_cover_balls he
  have hev : ∀ᶠ j in F, ∀ X ∈ t, |u j X - f X| < ε/3 := by
    rw [Filter.eventually_all_finite htf]
    intro X _
    have h1 : Tendsto (fun j => |u j X - f X|) F (𝓝 0) := by
      simpa using ((hf X).sub_const (f X)).abs
    exact h1.eventually_lt_const (by positivity)
  filter_upwards [hev, hu R] with j h1 h2 X hX
  obtain ⟨Y, hY, hXY⟩ := mem_iUnion₂.mp (hc (mem_closedBall_zero_iff.mpr hX))
  rw [mem_ball_iff_norm] at hXY
  have hY' : ‖Y‖ ≤ R := by simpa using ht hY
  have a := abs_le.mp (h2 X Y hX hY')
  have b := abs_lt.mp (h1 Y hY)
  have c := abs_le.mp (hfl X Y)
  have d : L*‖X-Y‖ ≤ ε/3 := by
    calc _ ≤ (L+1)*e := by gcongr; linarith
      _ = ε/3 := by simp only [e]; field_simp
  rw [abs_le]; constructor <;> linarith

theorem int_El {φ : V → ℝ} (h : Test φ) (a : V) : ∫ z, El a φ z = 0 := by
  have h1 (j : Fin 3) : ∫ z, pd j (pd j φ) z = 0 := by
    have ht := h.pd j
    have hi := (ht.pd j).integrable
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V))
      (f := fun _ => (1:ℝ)) (g := pd j φ) (v := Pi.single j 1)
      (by simp) (by simp only [one_mul]; exact hi) (by simpa using ht.integrable)
      (fun _ _ => differentiableAt_const _) (fun x _ => ht.smooth.differentiable (by simp) x)
    simp only [one_mul, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
      integral_zero, neg_zero] at this
    exact this
  unfold El
  rw [integral_finsetSum _ fun j _ => (((h.pd j).pd j).integrable).const_mul _]
  simp [integral_const_mul, h1]

/-- The region above a graph in a linear chart. -/
def Up (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) (g : (Fin 2 → ℝ) → ℝ) : Set V := {x | g (e x).1 < (e x).2}
def Dn (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) (g : (Fin 2 → ℝ) → ℝ) : Set V := {x | (e x).2 < g (e x).1}

theorem graph_null (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∀ᵐ x : V, x ∈ Up e g ∨ x ∈ Dn e g := by
  let S : Set ((Fin 2 → ℝ) × ℝ) := {q | q.2 = g q.1}
  have hS : MeasurableSet S := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have h0 : volume S = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
    refine Eventually.of_forall fun v => ?_
    have : Prod.mk v ⁻¹' S = {g v} := by ext t; simp [S]
    change volume (Prod.mk v ⁻¹' S) = 0
    rw [this]; simp
  have h1 : volume (e ⁻¹' S) = 0 := by
    have : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
    have : (volume : Measure ((Fin 2 → ℝ) × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hac : Measure.map e volume ≪ (volume : Measure ((Fin 2 → ℝ) × ℝ)) :=
      Measure.absolutelyContinuous_isAddHaarMeasure _ _
    rw [← Measure.map_apply e.continuous.measurable hS]
    exact hac h0
  rw [ae_iff]
  refine measure_mono_null ?_ h1
  intro x hx
  have hx' : ¬ (x ∈ Up e g ∨ x ∈ Dn e g) := hx
  push Not at hx'
  have a : ¬ g (e x).1 < (e x).2 := hx'.1
  have b : ¬ (e x).2 < g (e x).1 := hx'.2
  exact le_antisymm (not_lt.mp a) (not_lt.mp b)

theorem Up_open (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IsOpen (Up e g) := isOpen_lt (by fun_prop) (by fun_prop)
theorem Dn_open (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IsOpen (Dn e g) := isOpen_lt (by fun_prop) (by fun_prop)

theorem Dn_conn (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IsPreconnected (Dn e g) := by
  have h : Dn e g = (fun q : (Fin 2 → ℝ) × ℝ => e.symm (q.1, g q.1 + q.2)) '' (univ ×ˢ Iio 0) := by
    ext x
    constructor
    · intro hx
      have hx' : (e x).2 < g (e x).1 := hx
      refine ⟨((e x).1, (e x).2 - g (e x).1), ⟨mem_univ _, by simpa using hx'⟩, ?_⟩
      simp
    · rintro ⟨q, hq, rfl⟩
      have : q.2 < 0 := hq.2
      simp [Dn, this]
  rw [h]
  exact (isPreconnected_univ.prod isPreconnected_Iio).image _ (by fun_prop)

end OpenRange
