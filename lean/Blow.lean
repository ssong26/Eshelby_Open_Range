import Limit

/-! The limit problem: `f` Lipschitz, `Δf = ∂₃χ_U` with `U` the region above a Lipschitz graph,
    `∂₃f ≤ M` below the graph with equality at one point, is impossible for `M > 0`. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

/-- change of variables for a general kernel -/
theorem avg_eq (φ f : V → ℝ) (x : V) {r : ℝ} (hr : 0 < r) :
    ∫ z, f z * (r⁻¹^3 * tr φ r x z) = ∫ y, f (x + r • y) * φ y := by
  rw [← scale_int (fun y => f (x + r • y) * φ y) x hr]
  congr 1; ext z
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  unfold tr; ring

theorem DW_eq (f : V → ℝ) (x : V) {t : ℝ} (ht : 0 < t) :
    DW f x t = -(Z 1)⁻¹ * t⁻¹ * ∫ y, f (x + t • y) * e3 y := by
  unfold DW; rw [avg_eq e3 f x ht]

theorem param_cont {f φ : V → ℝ} (hf : Continuous f) (hφ : Test φ) (t : ℝ) :
    Continuous fun x => ∫ y, f (x + t • y) * φ y := by
  obtain ⟨_, B, _, _, hbd⟩ := compact_bound hφ.smooth.continuous hφ.cpt
  have h2 := continuous_parametric_integral_of_continuous (μ := (volume : Measure V))
    (f := fun (x : V) (y : V) => f (x + t • y) * φ y)
    ((hf.comp (by fun_prop : Continuous fun p : V × V => p.1 + t • p.2)).mul
      (hφ.smooth.continuous.comp continuous_snd))
    (isCompact_closedBall (0:V) B)
  refine h2.congr fun r => ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [mem_closedBall_zero_iff, not_le] at hy
  rw [(hbd y).2 hy, mul_zero]

section
variable {U : Set V} {f : V → ℝ} (H : Sys U f)
include H

theorem Sys.d3_has {O : Set V} (hO : IsOpen O) (hOU : ∀ z ∈ O, z ∉ U) {x : V} (hx : x ∈ O) :
    ∃ s > 0, ∀ t, 0 < t → t ≤ s → (∀ᶠ x' in 𝓝 x, d3 f x' = DW f x' t) ∧
      HasDerivAt (fun τ : ℝ => f (x + τ • ez)) (d3 f x) 0 ∧ ∀ y, ‖y‖ ≤ BB → x + t • y ∈ O := by
  obtain ⟨s, hs, hsO⟩ := Metric.isOpen_iff.mp hO x hx
  have hBB := BB_pos
  refine ⟨s/(4*BB), by positivity, fun t ht hts => ?_⟩
  have hBt : BB*t ≤ s/4 := by
    calc BB*t ≤ BB*(s/(4*BB)) := by gcongr
      _ = _ := by field_simp
  have key : ∀ x', ‖x' - x‖ < s/2 → HasDerivAt (fun τ : ℝ => f (x' + τ • ez)) (DW f x' t) 0 := by
    intro x' hx'
    refine H.d3_eq (s := s/2) (fun z hz => hOU z (hsO ?_)) ht (by linarith)
    rw [mem_ball_iff_norm]
    calc ‖z - x‖ = ‖(z - x') + (x' - x)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < s := by linarith
  refine ⟨?_, ?_, fun y hy => hsO ?_⟩
  · filter_upwards [Metric.ball_mem_nhds x (show 0 < s/2 by positivity)] with x' hx'
    exact (key x' (mem_ball_iff_norm.mp hx')).deriv
  · have := key x (by simp; positivity)
    unfold d3; rw [this.deriv]; exact this
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith

theorem Sys.d3_cont {O : Set V} (hO : IsOpen O) (hOU : ∀ z ∈ O, z ∉ U) {x : V} (hx : x ∈ O) :
    ContinuousAt (d3 f) x := by
  obtain ⟨s, hs, h⟩ := H.d3_has hO hOU hx
  have hc : Continuous fun x => DW f x s := by
    simp only [DW_eq f _ hs]
    exact continuous_const.mul (param_cont H.cont e3_test s)
  exact hc.continuousAt.congr ((h s hs le_rfl).1.mono fun _ h => h.symm)

theorem d3_le {L : ℝ} (hL : ∀ x x', |f x - f x'| ≤ L * ‖x - x'‖) (x : V) (τ : ℝ) :
    |(f (x + τ • ez) - f x)/τ| ≤ L := by
  have hL0 : 0 ≤ L := by
    have := (abs_nonneg _).trans (hL (x + ez) x)
    rwa [add_sub_cancel_left, ez_norm, mul_one] at this
  by_cases h : τ = 0
  · simp [h, hL0]
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr h)]
    have := hL (x + τ • ez) x
    rwa [add_sub_cancel_left, norm_smul, ez_norm, mul_one, Real.norm_eq_abs] at this

/-- mean value property of `∂₃f` -/
theorem Sys.d3_mean {L : ℝ} (hL : ∀ x x', |f x - f x'| ≤ L * ‖x - x'‖)
    {O : Set V} (hO : IsOpen O) (hOU : ∀ z ∈ O, z ∉ U) {x : V} (hx : x ∈ O) {t : ℝ} (ht : 0 < t)
    (hB : ∀ y, ‖y‖ ≤ BB → x + t • y ∈ O) :
    ∃ t', 0 < t' ∧ t' ≤ t ∧ (Integrable fun y => d3 f (x + t' • y) * eta 1 y) ∧
      ∫ y, d3 f (x + t' • y) * eta 1 y = Z 1 * d3 f x := by
  obtain ⟨s, hs, hsO⟩ := Metric.isOpen_iff.mp hO x hx
  have hBB := BB_pos
  let t' := min t (s/(4*BB))
  have ht' : 0 < t' := by positivity
  have hBt : BB*t' ≤ s/4 := by
    calc BB*t' ≤ BB*(s/(4*BB)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hmem : ∀ y, ‖y‖ ≤ BB → x + t' • y ∈ O := by
    intro y hy
    apply hsO
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht']
    nlinarith
  have het := eta_test one_pos'
  have hder : ∀ y, ‖y‖ ≤ BB → HasDerivAt (fun τ : ℝ => f (x + t' • y + τ • ez)) (d3 f (x + t' • y)) 0 := by
    intro y hy
    obtain ⟨s, hs, h⟩ := H.d3_has hO hOU (hmem y hy)
    exact (h s hs le_rfl).2.1
  let τ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hτp : ∀ n, 0 < τ n := fun n => by positivity
  have hτw : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ0, Eventually.of_forall fun n => (hτp n).ne'⟩
  let q : ℕ → V → ℝ := fun n y => (f (x + t' • y + τ n • ez) - f (x + t' • y))/τ n * eta 1 y
  have hqlim : ∀ y, Tendsto (fun n => q n y) atTop (𝓝 (d3 f (x + t' • y) * eta 1 y)) := by
    intro y
    by_cases hy : ‖y‖ ≤ BB
    · have := (hasDerivAt_iff_tendsto_slope_zero.mp (hder y hy)).comp hτw
      refine Tendsto.mul_const _ (this.congr fun n => ?_)
      simp [div_eq_inv_mul]
    · have h0 := BB_eta (not_le.mp hy).le
      simp [q, h0]
  have hqm : ∀ n, AEStronglyMeasurable (q n) volume := by
    intro n
    have := H.cont
    have := het.smooth.continuous
    exact (by fun_prop : Continuous (q n)).aestronglyMeasurable
  have hqb : ∀ n, ∀ᵐ y : V, ‖q n y‖ ≤ L * eta 1 y := by
    intro n
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eta_nonneg 1 y)]
    exact mul_le_mul_of_nonneg_right (d3_le H hL _ _) (eta_nonneg 1 y)
  have hI := tendsto_integral_of_dominated_convergence (fun y => L * eta 1 y) hqm
    (het.integrable.const_mul L) hqb (Eventually.of_forall hqlim)
  refine ⟨t', ht', min_le_left _ _, ?_, ?_⟩
  · refine Integrable.mono' (het.integrable.const_mul L)
      (aestronglyMeasurable_of_tendsto_ae atTop hqm (Eventually.of_forall hqlim)) ?_
    refine Eventually.of_forall fun y => ?_
    exact le_of_tendsto (hqlim y).norm (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eta_nonneg 1 y)]
      exact mul_le_mul_of_nonneg_right (d3_le H hL _ _) (eta_nonneg 1 y))
  · refine tendsto_nhds_unique hI ?_
    have hx0 : HasDerivAt (fun τ : ℝ => f (x + τ • ez)) (d3 f x) 0 := by
      have := hder 0 (by simpa using hBB.le); simpa using this
    have h2 := ((hasDerivAt_iff_tendsto_slope_zero.mp hx0).comp hτw).const_mul (Z 1)
    refine h2.congr' ?_
    have hev : ∀ᶠ n in atTop, |τ n| < s/4 := by
      have := hτ0.abs; rw [abs_zero] at this
      exact this.eventually_lt_const (by positivity)
    filter_upwards [hev] with n hn
    have m1 := H.mean (x := x + τ n • ez) (s := s/2) (t := t') (by
      intro z hz
      apply hOU z (hsO _)
      rw [mem_ball_iff_norm]
      have h3 : ‖τ n • ez‖ = |τ n| := by rw [norm_smul, ez_norm, mul_one, Real.norm_eq_abs]
      calc ‖z - x‖ = ‖(z - (x + τ n • ez)) + τ n • ez‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < s := by linarith) ht' (by linarith)
    have m2 := H.mean (x := x) (s := s/2) (t := t') (by
      intro z hz
      exact hOU z (hsO (mem_ball_iff_norm.mpr (by linarith)))) ht' (by linarith)
    rw [W_eq 1 f _ ht'] at m1 m2
    have hc := H.cont
    have he := het.smooth.continuous
    have i1 : Integrable fun y => f (x + τ n • ez + t' • y) * eta 1 y :=
      (by fun_prop : Continuous fun y => f (x + τ n • ez + t' • y) * eta 1 y).integrable_of_hasCompactSupport
        het.cpt.mul_left
    have i2 : Integrable fun y => f (x + t' • y) * eta 1 y :=
      (by fun_prop : Continuous fun y => f (x + t' • y) * eta 1 y).integrable_of_hasCompactSupport
        het.cpt.mul_left
    have e : ∀ y, q n y = (τ n)⁻¹ * (f (x + τ n • ez + t' • y) * eta 1 y - f (x + t' • y) * eta 1 y) := by
      intro y
      simp only [q]
      rw [show x + t' • y + τ n • ez = x + τ n • ez + t' • y by abel]
      ring
    simp only [e, integral_const_mul]
    rw [integral_sub i1 i2, m1, m2]
    simp
    ring

end

/-- **The limit problem has no solution.** -/
theorem no_limit (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g)
    {f : V → ℝ} (H : Sys (Up e g) f) {L M : ℝ} (hL : ∀ x x', |f x - f x'| ≤ L * ‖x - x'‖)
    (hM : 0 < M) (hle : ∀ x ∈ Dn e g, d3 f x ≤ M) {p : V} (hp : p ∈ Dn e g) (hpM : d3 f p = M) :
    False := by
  have hBB := BB_pos
  have hO := Dn_open e hg
  have hOU : ∀ z ∈ Dn e g, z ∉ Up e g := by
    intro z hz h
    have a : (e z).2 < g (e z).1 := hz
    have b : g (e z).1 < (e z).2 := h
    linarith
  have het := eta_test one_pos'
  -- strong maximum principle
  have hall : ∀ x ∈ Dn e g, d3 f x = M := by
    let S := {x | x ∈ Dn e g ∧ d3 f x = M}
    let T := {x | x ∈ Dn e g ∧ d3 f x < M}
    have hSo : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hx, hxM⟩
      obtain ⟨s, hs, h⟩ := H.d3_has hO hOU hx
      obtain ⟨-, -, hB⟩ := h s hs le_rfl
      obtain ⟨t, ht, hts, hi, hm⟩ := H.d3_mean hL hO hOU hx hs hB
      have hmem : ∀ y, ‖y‖ ≤ BB → x + t • y ∈ Dn e g := (h t ht hts).2.2
      have hz : ∫ y, (M - d3 f (x + t • y)) * eta 1 y = 0 := by
        have : ∀ y, (M - d3 f (x + t • y)) * eta 1 y = M * eta 1 y - d3 f (x + t • y) * eta 1 y :=
          fun y => by ring
        simp only [this]
        rw [integral_sub (het.integrable.const_mul M) hi, hm, integral_const_mul, hxM]
        unfold Z; ring
      have hnn : ∀ y, 0 ≤ (M - d3 f (x + t • y)) * eta 1 y := by
        intro y
        by_cases hy : ‖y‖ ≤ BB
        · exact mul_nonneg (sub_nonneg.mpr (hle _ (hmem y hy))) (eta_nonneg 1 y)
        · rw [BB_eta (not_le.mp hy).le, mul_zero]
      have hc : Continuous fun y => (M - d3 f (x + t • y)) * eta 1 y := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : ‖y‖ ≤ BB
        · have h1 := H.d3_cont hO hOU (hmem y hy)
          have h2 : ContinuousAt (fun y : V => d3 f (x + t • y)) y :=
            ContinuousAt.comp (f := fun y : V => x + t • y) h1 (by fun_prop)
          exact (continuousAt_const.sub h2).mul het.smooth.continuous.continuousAt
        · have : (fun y => (M - d3 f (x + t • y)) * eta 1 y) =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)]
              with y' hy'
            rw [BB_eta (le_of_lt hy'), mul_zero]
          exact continuousAt_const.congr this.symm
      have hi2 : Integrable fun y => (M - d3 f (x + t • y)) * eta 1 y :=
        hc.integrable_of_hasCompactSupport het.cpt.mul_left
      have h0 := (integral_eq_zero_iff_of_nonneg hnn hi2).mp hz
      have h0' : (fun y => (M - d3 f (x + t • y)) * eta 1 y) = 0 :=
        Continuous.ae_eq_iff_eq volume hc continuous_zero |>.mp h0
      have hη0 : ∀ᶠ y : V in 𝓝 0, 0 < eta 1 y := by
        apply het.smooth.continuous.continuousAt.eventually_const_lt
        exact (eta_nonneg 1 0).lt_of_ne' eta_zero_ne
      have hyB : ∀ᶠ y : V in 𝓝 0, ‖y‖ ≤ BB := by
        filter_upwards [Metric.ball_mem_nhds (0:V) hBB] with y hy
        exact (mem_ball_zero_iff.mp hy).le
      have hgood : ∀ᶠ y : V in 𝓝 0, x + t • y ∈ S := by
        filter_upwards [hη0, hyB] with y h1 h2
        refine ⟨hmem y h2, ?_⟩
        have := congrFun h0' y
        have h3 := (mul_eq_zero.mp this).resolve_right h1.ne'
        linarith
      have hmap : Tendsto (fun z : V => t⁻¹ • (z - x)) (𝓝 x) (𝓝 0) := by
        have : Continuous fun z : V => t⁻¹ • (z - x) := by fun_prop
        simpa using this.tendsto x
      filter_upwards [hmap.eventually hgood] with z hz
      rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at hz
    have hTo : IsOpen T := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hx, hxM⟩
      filter_upwards [hO.mem_nhds hx, (H.d3_cont hO hOU hx).eventually_lt_const hxM] with z a b
      exact ⟨a, b⟩
    intro x hx
    by_contra hne
    obtain ⟨z, -, h1, h2⟩ := Dn_conn e hg S T hSo hTo
      (fun z hz => (hle z hz).lt_or_eq.elim (fun h => Or.inr ⟨hz, h⟩) (fun h => Or.inl ⟨hz, h⟩))
      ⟨p, hp, hp, hpM⟩ ⟨x, hx, hx, lt_of_le_of_ne (hle x hx) hne⟩
    exact h2.2.ne h1.2
  -- the elliptic equation for `U`
  have hU := Up_open e hg
  have hUD : ∀ᵐ x : V, x ∈ Up e g ∨ x ∈ Dn e g := graph_null e hg
  have hell : ∀ φ, Test φ → ∫ z in Up e g, (M * El 1 φ z + pd 2 (pd 2 φ) z) = 0 := by
    intro φ hφ
    obtain ⟨hEc, hEs⟩ := hφ.el 1
    have hE : Integrable (El 1 φ) := hEc.integrable_of_hasCompactSupport hEs
    have hP := ((hφ.pd 2).pd 2).integrable
    let τ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
    have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hτp : ∀ n, 0 < τ n := fun n => by positivity
    have hτw : Tendsto τ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hτ0, Eventually.of_forall fun n => (hτp n).ne'⟩
    -- translate the equation
    have hshift : ∀ s : ℝ, ∫ z, f (z + s • ez) * El 1 φ z =
        -∫ z in Up e g, pd 2 φ (z - s • ez) := by
      intro s
      have h := H.eqn _ (hφ.tr one_ne_zero (s • ez))
      simp only [el_tr hφ, pd_tr hφ.smooth, inv_one, one_pow, one_mul] at h
      unfold tr at h
      simp only [inv_one, one_smul] at h
      rw [← h, ← integral_sub_right_eq_self _ (s • ez)]
      congr 1; ext z; rw [sub_add_cancel]
    have hL1 : Tendsto (fun n => ∫ z, (f (z + τ n • ez) - f z)/τ n * El 1 φ z) atTop
        (𝓝 (∫ z, (Dn e g).indicator (fun _ => M) z * El 1 φ z)) := by
      apply tendsto_integral_of_dominated_convergence (fun z => L * |El 1 φ z|)
      · intro n
        have := H.cont
        exact (by fun_prop : Continuous _).aestronglyMeasurable
      · exact hE.abs.const_mul L
      · intro n
        refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (d3_le H hL _ _) (abs_nonneg _)
      · filter_upwards [hUD] with z hz
        apply Tendsto.mul_const
        rcases hz with hz | hz
        · rw [indicator_of_notMem (fun h => hOU z h hz)]
          apply tendsto_const_nhds.congr'
          have h1 : Tendsto (fun n => z + τ n • ez) atTop (𝓝 z) := by
            simpa using tendsto_const_nhds.add (hτ0.smul_const ez)
          filter_upwards [h1.eventually (hU.mem_nhds hz)] with n hn
          rw [H.zero _ hn, H.zero _ hz]; simp
        · rw [indicator_of_mem hz, ← hall z hz]
          obtain ⟨s, hs, h⟩ := H.d3_has hO hOU hz
          have := (hasDerivAt_iff_tendsto_slope_zero.mp (h s hs le_rfl).2.1).comp hτw
          refine this.congr fun n => ?_
          simp [div_eq_inv_mul]
    have hR1 : Tendsto (fun n => -∫ z in Up e g, (pd 2 φ (z - τ n • ez) - pd 2 φ z)/τ n) atTop
        (𝓝 (∫ z in Up e g, pd 2 (pd 2 φ) z)) := by
      obtain ⟨C, hC⟩ := (hφ.pd 2).smooth.lipschitzWith_of_hasCompactSupport (hφ.pd 2).cpt (by simp)
      obtain ⟨_, B, _, hB, hbd⟩ := compact_bound (hφ.pd 2).smooth.continuous (hφ.pd 2).cpt
      have hK := isCompact_closedBall (0:V) (B+1)
      have key := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Up e g))
        (F := fun n z => (pd 2 φ (z - τ n • ez) - pd 2 φ z)/τ n)
        (f := fun z => -pd 2 (pd 2 φ) z)
        ((Metric.closedBall (0:V) (B+1)).indicator fun _ => (C:ℝ))
        (fun n => by
          have := (hφ.pd 2).smooth.continuous
          exact (by fun_prop : Continuous _).aestronglyMeasurable)
        (((integrable_indicator_iff hK.measurableSet).mpr
          (integrableOn_const hK.measure_lt_top.ne)).integrableOn)
        (fun n => Eventually.of_forall fun z => by
          have hτ1 : τ n ≤ 1 := by
            simp only [τ]; rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
          have h3 : ‖τ n • ez‖ = τ n := by
            rw [norm_smul, ez_norm, mul_one, Real.norm_eq_abs, abs_of_pos (hτp n)]
          by_cases hz : z ∈ Metric.closedBall (0:V) (B+1)
          · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_div, abs_of_pos (hτp n),
              div_le_iff₀ (hτp n)]
            have := hC.dist_le_mul (z - τ n • ez) z
            rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, h3] at this
            exact this
          · rw [indicator_of_notMem hz]
            rw [mem_closedBall_zero_iff, not_le] at hz
            have := norm_sub_norm_le z (τ n • ez)
            rw [(hbd _).2 (by linarith), (hbd z).2 (by linarith)]; simp)
        (Eventually.of_forall fun z => by
          have h1 : HasDerivAt (fun s : ℝ => pd 2 φ (z - s • ez)) (-pd 2 (pd 2 φ) z) 0 := by
            have h2 : HasDerivAt (fun s : ℝ => z - s • ez) (-ez) 0 := by
              simpa using ((hasDerivAt_id (0:ℝ)).smul_const ez).const_sub z
            have h3 : HasFDerivAt (pd 2 φ) (fderiv ℝ (pd 2 φ) z) (z - (0:ℝ) • ez) := by
              rw [zero_smul, sub_zero]
              exact ((hφ.pd 2).smooth.differentiable (by simp) z).hasFDerivAt
            refine (h3.comp_hasDerivAt (0:ℝ) h2).congr_deriv ?_
            rw [map_neg]; rfl
          have := (hasDerivAt_iff_tendsto_slope_zero.mp h1).comp hτw
          refine this.congr fun n => ?_
          simp [div_eq_inv_mul])
      have := key.neg
      rwa [integral_neg, neg_neg] at this
    have heq : ∀ n, ∫ z, (f (z + τ n • ez) - f z)/τ n * El 1 φ z =
        -∫ z in Up e g, (pd 2 φ (z - τ n • ez) - pd 2 φ z)/τ n := by
      intro n
      have h1 := hshift (τ n)
      have h2 := hshift 0
      simp only [zero_smul, add_zero, sub_zero] at h2
      have i1 := mul_tr_integrable (f := fun z => f (z + τ n • ez))
        ((by have := H.cont; fun_prop : Continuous fun z => f (z + τ n • ez)).locallyIntegrable) hEc hEs
      have i2 := mul_tr_integrable H.cont.locallyIntegrable hEc hEs
      have i3 := ((hφ.pd 2).integrable.comp_sub_right (τ n • ez)).integrableOn (s := Up e g)
      have i4 := (hφ.pd 2).integrable.integrableOn (s := Up e g)
      have e1 : (fun z => (f (z + τ n • ez) - f z)/τ n * El 1 φ z) =
          fun z => (τ n)⁻¹ * (f (z + τ n • ez) * El 1 φ z - f z * El 1 φ z) := by
        ext z; ring
      have e2 : (fun z => (pd 2 φ (z - τ n • ez) - pd 2 φ z)/τ n) =
          fun z => (τ n)⁻¹ * (pd 2 φ (z - τ n • ez) - pd 2 φ z) := by
        ext z; ring
      have q1 := integral_sub i1 i2
      rw [e1, e2, integral_const_mul, integral_const_mul, q1, h1, h2, integral_sub i3 i4]
      ring
    have hlim := tendsto_nhds_unique (hL1.congr heq) hR1
    have h3 : ∫ z, (Dn e g).indicator (fun _ => M) z * El 1 φ z = -(M * ∫ z in Up e g, El 1 φ z) := by
      have h4 : ∫ z, El 1 φ z = 0 := int_El hφ 1
      have h5 : (∫ z, (Dn e g).indicator (fun _ => M) z * El 1 φ z) =
          ∫ z, (M * El 1 φ z - (Up e g).indicator (fun z => M * El 1 φ z) z) := by
        apply integral_congr_ae
        filter_upwards [hUD] with z hz
        rcases hz with hz | hz
        · rw [indicator_of_notMem (fun h => hOU z h hz), indicator_of_mem hz]; ring
        · rw [indicator_of_mem hz, indicator_of_notMem (hOU z hz)]; ring
      rw [h5, integral_sub (hE.const_mul M) ((hE.const_mul M).indicator hU.measurableSet),
        integral_indicator hU.measurableSet, integral_const_mul, integral_const_mul, h4]
      ring
    rw [h3] at hlim
    rw [integral_add (hE.const_mul M).integrableOn hP.integrableOn, integral_const_mul, ← hlim]
    ring
  let a : V := fun j => if j = 2 then M + 1 else M
  have ha : ∀ j, 0 < a j := by intro j; simp only [a]; split_ifs <;> positivity
  have hEa : ∀ φ, El a φ = fun z => M * El 1 φ z + pd 2 (pd 2 φ) z := by
    intro φ; ext z
    simp [El, Fin.sum_univ_three, a]; ring
  have hq : e.symm ((0 : Fin 2 → ℝ), g 0 + 1) ∈ Up e g := by simp [Up]
  refine no_elliptic_set ha hU hq (q := p) ?_ (fun φ hφ => by rw [hEa]; exact hell φ hφ)
  exact mem_interior.mpr ⟨Dn e g, fun z hz => hOU z hz, hO, hp⟩

end OpenRange
