import Growth

/-! Local Lipschitz bound for `w` and a formula for `∂₃w` outside the inclusion. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

theorem avg_bound {φ : V → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (h0 : ∀ z : V, BB ≤ ‖z‖ → φ z = 0) {f : V → ℝ} {x : V} {t m : ℝ} (ht : 0 < t)
    (hf : ∀ z, ‖z - x‖ ≤ BB * t → |f z| ≤ m) :
    |∫ z, f z * (t⁻¹^3 * tr φ t x z)| ≤ m * ∫ y, |φ y| := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hf x (by simpa using by have := BB_pos; positivity))
  have hi : Integrable fun y => |φ y| := (hφ.integrable_of_hasCompactSupport hs).abs
  calc _ ≤ ∫ z, ‖f z * (t⁻¹^3 * tr φ t x z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, m * (t⁻¹^3 * |φ (t⁻¹ • (z - x))|) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      · have h1 : Integrable fun z : V => |φ (t⁻¹ • z)| := hi.comp_smul (inv_ne_zero ht.ne')
        exact ((h1.comp_sub_right x).const_mul _).const_mul _
      · refine Eventually.of_forall fun z => ?_
        change ‖_‖ ≤ _
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (show 0 < t⁻¹^3 by positivity)]
        by_cases hz : ‖z - x‖ ≤ BB * t
        · have := hf z hz
          change |f z| * (t⁻¹^3 * |φ (t⁻¹ • (z - x))|) ≤ m * (t⁻¹^3 * |φ (t⁻¹ • (z - x))|)
          gcongr
        · rw [tr_zero h0 ht (not_le.mp hz).le]
          simp; positivity
    _ = m * ∫ z, t⁻¹^3 * (fun y => |φ y|) (t⁻¹ • (z - x)) := integral_const_mul _ _
    _ = _ := by rw [scale_int (fun y => |φ y|) x ht]

/-- averages are Lipschitz in the centre -/
theorem W_lip : ∃ C, 0 ≤ C ∧ ∀ (f : V → ℝ), Continuous f → ∀ (x x' : V) (t m : ℝ), 0 < t →
    (∀ z, ‖z - x‖ ≤ BB * t + ‖x - x'‖ → |f z| ≤ m) →
    |W 1 f x t - W 1 f x' t| ≤ C * m * ‖x - x'‖ / t := by
  obtain ⟨C, hC⟩ := (eta_test one_pos').smooth.lipschitzWith_of_hasCompactSupport
    (eta_test one_pos').cpt (by simp)
  let N := volume.real (Metric.closedBall (0:V) BB)
  refine ⟨2*C*N, by positivity, fun f hf x x' t m ht hm => ?_⟩
  have hBB := BB_pos
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm x (by simp; positivity))
  let F : V → ℝ := fun z => f z * (t⁻¹^3 * tr (eta 1) t x z) - f z * (t⁻¹^3 * tr (eta 1) t x' z)
  have hi (x : V) : Integrable (fun z => f z * (t⁻¹^3 * tr (eta 1) t x z)) := by
    have h := (eta_test one_pos').tr ht.ne' x
    exact mul_tr_integrable hf.locallyIntegrable (h.smooth.continuous.const_mul _) h.cpt.mul_left
  have e : W 1 f x t - W 1 f x' t = ∫ z, F z := (integral_sub (hi x) (hi x')).symm
  let S := Metric.closedBall x (BB*t) ∪ Metric.closedBall x' (BB*t)
  have hv (x : V) : volume.real (Metric.closedBall x (BB*t)) = t^3 * N := by
    have h := Measure.addHaar_closedBall_mul (volume : Measure V) x ht.le BB_pos.le
    unfold N Measure.real
    rw [mul_comm BB t, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; simp
  have hS : volume S < ⊤ := measure_union_lt_top (isCompact_closedBall _ _).measure_lt_top
    (isCompact_closedBall _ _).measure_lt_top
  have h0 : ∀ z, z ∉ S → F z = 0 := by
    intro z hz
    simp only [S, mem_union, not_or, mem_closedBall_iff_norm, not_le] at hz
    simp only [F]
    rw [tr_zero (fun _ => BB_eta) ht hz.1.le, tr_zero (fun _ => BB_eta) ht hz.2.le]; simp
  rw [e, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hb : ∀ z ∈ S, ‖F z‖ ≤ m * (t⁻¹^3 * (C * (‖x-x'‖/t))) := by
    intro z hz
    have h1 : |f z| ≤ m := by
      apply hm
      rcases hz with hz | hz
      · rw [mem_closedBall_iff_norm] at hz; linarith [norm_nonneg (x-x')]
      · rw [mem_closedBall_iff_norm] at hz
        calc ‖z - x‖ = ‖(z - x') - (x - x')‖ := by congr 1; abel
          _ ≤ ‖z - x'‖ + ‖x - x'‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
    have h2 := hC.dist_le_mul (t⁻¹ • (z - x)) (t⁻¹ • (z - x'))
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, show z - x - (z - x') = -(x - x') by abel,
      norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div] at h2
    have e2 : F z = f z * (t⁻¹^3 * (tr (eta 1) t x z - tr (eta 1) t x' z)) := by
      simp only [F]; ring
    rw [e2, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < t⁻¹^3 by positivity)]
    gcongr
    exact h2
  refine (norm_setIntegral_le_of_norm_le_const hS hb).trans ?_
  have h3 : volume.real S ≤ 2*(t^3*N) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hv, hv]; linarith
  calc _ ≤ m * (t⁻¹^3 * (C * (‖x-x'‖/t))) * (2*(t^3*N)) := by gcongr
    _ = _ := by field_simp

theorem Sys.dist_bound {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (hb : Bornology.IsBounded Ω)
    (hI : InnerBall Ω) : ∃ K r₁ : ℝ, 0 ≤ K ∧ 0 < r₁ ∧ ∀ x,
      Metric.infDist x (closure Ω) ≤ r₁ → closure Ω ≠ ∅ →
        |w x| ≤ K * Metric.infDist x (closure Ω) := by
  obtain ⟨K, r₁, hK, hr, h⟩ := H.growth hb hI
  refine ⟨K, r₁, hK, hr, fun x hx hne => ?_⟩
  by_cases hxc : x ∈ closure Ω
  · rw [H.zero_closure hxc, abs_zero]; have := Metric.infDist_nonneg (x := x) (s := closure Ω); positivity
  obtain ⟨p, hp, hpd⟩ := hb.isCompact_closure.exists_infDist_eq_dist
    (nonempty_iff_ne_empty.mpr hne) x
  obtain ⟨q, hq, hqf⟩ : ∃ q ∈ segment ℝ x p, q ∈ closure Ω \ interior (closure Ω) := by
    by_contra hno
    push Not at hno
    have hp2 : p ∈ interior (closure Ω) := by
      by_contra h2; exact hno p (right_mem_segment ℝ x p) ⟨hp, h2⟩
    obtain ⟨u, -, hu1, hu2⟩ := (convex_segment x p).isPreconnected (interior (closure Ω))
      (closure Ω)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun u hu => by
        by_cases h1 : u ∈ closure Ω
        · left; by_contra h2; exact hno u hu ⟨h1, h2⟩
        · right; exact h1)
      ⟨p, right_mem_segment ℝ x p, hp2⟩ ⟨x, left_mem_segment ℝ x p, hxc⟩
    exact hu2 (interior_subset hu1)
  have hqf' : q ∈ frontier Ω := by
    exact ⟨hqf.1, fun h2 => hqf.2 (interior_mono subset_closure h2)⟩
  have hle : ‖x - q‖ ≤ Metric.infDist x (closure Ω) := by
    rw [hpd]
    obtain ⟨a, b, ha, hb', hab, rfl⟩ := hq
    have : x - (a • x + b • p) = b • (x - p) := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb', dist_eq_norm]
    nlinarith [norm_nonneg (x-p)]
  exact (h q hqf' x (hle.trans hx)).trans (by gcongr)

theorem free_ball {Ω : Set V} (x : V) :
    ∀ z, ‖z - x‖ < Metric.infDist x (closure Ω) → z ∉ Ω := by
  intro z hz hΩ
  have := Metric.infDist_le_dist_of_mem (x := x) (subset_closure hΩ)
  rw [dist_comm, dist_eq_norm] at this
  linarith

theorem Sys.lip {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (hb : Bornology.IsBounded Ω)
    (hI : InnerBall Ω) (hne : closure Ω ≠ ∅) : ∃ L r₂ : ℝ, 0 ≤ L ∧ 0 < r₂ ∧ ∀ x x',
      Metric.infDist x (closure Ω) ≤ r₂ → Metric.infDist x' (closure Ω) ≤ r₂ →
        |w x - w x'| ≤ L * ‖x - x'‖ := by
  obtain ⟨K, r₁, hK, hr, h⟩ := H.dist_bound hb hI
  obtain ⟨C, hC, hW⟩ := W_lip
  have hZ : 0 < Z 1 := Z_pos one_pos'
  have hBB := BB_pos
  refine ⟨5*K + 4*BB*C*K/Z 1, r₁/2, by positivity, by positivity, fun x x' hx hx' => ?_⟩
  set d := Metric.infDist x (closure Ω) with hd
  set η := ‖x - x'‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  have hlip (u v : V) : Metric.infDist u (closure Ω) ≤ Metric.infDist v (closure Ω) + ‖u - v‖ := by
    have := Metric.infDist_le_infDist_add_dist (s := closure Ω) (x := u) (y := v)
    rwa [dist_eq_norm] at this
  rcases le_or_gt d (2*η) with hc | hc
  · have h1 := h x (by linarith) hne
    have h2 := h x' (by linarith) hne
    have h3 := hlip x' x
    rw [norm_sub_rev, ← hη, ← hd] at h3
    have h4 : K * d ≤ K * (2*η) := by gcongr
    have h5 : K * Metric.infDist x' (closure Ω) ≤ K * (3*η) := by gcongr; linarith
    have h6 : 0 ≤ 4*BB*C*K/Z 1 * η := by positivity
    calc |w x - w x'| ≤ |w x| + |w x'| := abs_sub _ _
      _ ≤ 5*K*η := by linarith
      _ ≤ _ := by linarith
  · have hd0 : 0 < d := by linarith
    let t := d/(2*BB)
    have ht : 0 < t := by positivity
    have hBt : BB*t = d/2 := by simp only [t]; field_simp
    have m1 := H.mean (free_ball x) ht (by rw [hBt]; linarith)
    have h3 := hlip x x'
    have m2 := H.mean (free_ball x') ht (by rw [hBt]; rw [← hη, ← hd] at h3; linarith)
    have h4 := hW w H.cont x x' t (K*(2*d)) ht (by
      intro z hz
      rw [hBt] at hz
      have h5 := hlip z x
      have h6 : Metric.infDist z (closure Ω) ≤ 2*d := by linarith
      exact (h z (by linarith) hne).trans (by gcongr))
    rw [m1, m2, ← mul_sub, abs_mul, abs_of_pos hZ] at h4
    have h5 : C*(K*(2*d))*‖x-x'‖/t = 4*BB*C*K*η := by simp only [t]; field_simp; ring
    rw [h5] at h4
    have h6 : |w x - w x'| ≤ 4*BB*C*K/Z 1*η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hZ]; linarith
    have : 0 ≤ 5*K*η := by positivity
    linarith

/-! ### The vertical derivative -/
def ez : V := Pi.single 2 1
def d3 (w : V → ℝ) (x : V) : ℝ := deriv (fun τ : ℝ => w (x + τ • ez)) 0
def DW (w : V → ℝ) (x : V) (t : ℝ) : ℝ := -(Z 1)⁻¹ * t⁻¹ * ∫ z, w z * (t⁻¹^3 * tr e3 t x z)

theorem ez_norm : ‖ez‖ = 1 := by unfold ez; rw [Pi.norm_single]; simp

theorem W_space {w : V → ℝ} (hw : Continuous w) (x : V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => W 1 w (x + τ • ez) t) (-(t⁻¹ * ∫ z, w z * (t⁻¹^3 * tr e3 t x z))) 0 := by
  obtain ⟨C, _, hC, _, hbd⟩ := compact_bound e3_test.smooth.continuous e3_test.cpt
  have hBB := BB_pos
  let K := Metric.closedBall x (BB*t+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0:ℝ))
    (s := Metric.ball 0 1)
    (F := fun τ z => w z * (t⁻¹^3 * tr (eta 1) t (x + τ • ez) z))
    (F' := fun τ z => w z * (-(t⁻¹ * (t⁻¹^3 * tr e3 t (x + τ • ez) z))))
    (bound := K.indicator fun z => |w z| * (t⁻¹ * (t⁻¹^3 * C)))
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun τ => by
      have h := (eta_test one_pos').tr ht.ne' (x + τ • ez)
      exact (hw.mul (h.smooth.continuous.const_mul (t⁻¹^3))).aestronglyMeasurable)
    (by
      have h := (eta_test one_pos').tr ht.ne' (x + (0:ℝ) • ez)
      exact mul_tr_integrable hw.locallyIntegrable (h.smooth.continuous.const_mul (t⁻¹^3)) h.cpt.mul_left)
    (by
      have h := e3_test.tr ht.ne' (x + (0:ℝ) • ez)
      exact (hw.mul ((h.smooth.continuous.const_mul (t⁻¹^3)).const_mul t⁻¹).neg).aestronglyMeasurable)
    (by
      refine Eventually.of_forall fun z τ hτ => ?_
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hτ
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul,
          abs_of_pos (show 0 < t⁻¹ by positivity), abs_of_pos (show 0 < t⁻¹^3 by positivity)]
        have := (hbd (t⁻¹ • (z - (x + τ • ez)))).1
        unfold tr
        gcongr
      · rw [indicator_of_notMem hz, tr_zero (fun _ => BB_e3) ht]
        · simp
        · rw [mem_closedBall_iff_norm, not_le] at hz
          have h1 : ‖τ • ez‖ = |τ| := by rw [norm_smul, ez_norm, mul_one, Real.norm_eq_abs]
          have h2 := norm_sub_norm_le (z - x) (τ • ez)
          rw [show z - (x + τ • ez) = z - x - τ • ez by abel]
          linarith)
    (by
      have h1 := (hw.locallyIntegrable.integrableOn_isCompact (μ := volume) hK).norm.mul_const (t⁻¹ * (t⁻¹^3 * C))
      exact (integrable_indicator_iff hK.measurableSet).mpr h1)
    (by
      refine Eventually.of_forall fun z τ _ => ?_
      have h1 : HasDerivAt (fun τ : ℝ => t⁻¹ • (z - (x + τ • ez))) (t⁻¹ • (-ez)) τ := by
        have := (((hasDerivAt_id τ).smul_const ez).const_add x).const_sub z
        have h3 : HasDerivAt (fun τ : ℝ => t⁻¹ • (z - (x + τ • ez))) _ τ := this.const_smul t⁻¹
        exact h3.congr_deriv (by simp)
      have h2 := ((eta_test one_pos').smooth.differentiable (by simp)
        (t⁻¹ • (z - (x + τ • ez)))).hasFDerivAt.comp_hasDerivAt τ h1
      refine ((h2.const_mul (t⁻¹^3)).const_mul (w z)).congr_deriv ?_
      rw [← e3_eq]
      unfold tr pd ez
      rw [map_smul, map_neg, smul_eq_mul]
      ring)
  refine key.2.congr_deriv ?_
  rw [← integral_const_mul, ← integral_neg]
  congr 1; ext z
  rw [zero_smul, add_zero]
  ring

theorem Sys.d3_eq {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) {x : V} {s t : ℝ}
    (hs : ∀ z, ‖z - x‖ < s → z ∉ Ω) (ht : 0 < t) (hts : BB * t < s) :
    HasDerivAt (fun τ : ℝ => w (x + τ • ez)) (DW w x t) 0 := by
  have hZ : 0 < Z 1 := Z_pos one_pos'
  have h1 := (W_space H.cont x ht).const_mul (Z 1)⁻¹
  have h2 : (fun τ : ℝ => w (x + τ • ez)) =ᶠ[𝓝 0] fun τ => (Z 1)⁻¹ * W 1 w (x + τ • ez) t := by
    have : ∀ᶠ τ : ℝ in 𝓝 0, |τ| < s - BB*t := by
      have hc : Continuous fun τ : ℝ => |τ| := continuous_abs
      exact hc.continuousAt.eventually_lt continuousAt_const (by simp; linarith)
    filter_upwards [this] with τ hτ
    rw [H.mean (s := BB*t) _ ht le_rfl, inv_mul_cancel_left₀ hZ.ne']
    intro z hz
    apply hs
    have h3 : ‖τ • ez‖ = |τ| := by rw [norm_smul, ez_norm, mul_one, Real.norm_eq_abs]
    calc ‖z - x‖ = ‖(z - (x + τ • ez)) + τ • ez‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < s := by linarith
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  unfold DW; ring

theorem DW_bound {w : V → ℝ} {x : V} {t m : ℝ} (ht : 0 < t)
    (hf : ∀ z, ‖z - x‖ ≤ BB * t → |w z| ≤ m) :
    |DW w x t| ≤ (Z 1)⁻¹ * t⁻¹ * (m * ∫ y, |e3 y|) := by
  have hZ : 0 < Z 1 := Z_pos one_pos'
  unfold DW
  rw [abs_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]
  gcongr
  exact avg_bound e3_test.smooth.continuous e3_test.cpt (fun _ => BB_e3) ht hf

end OpenRange
