import Scale

/-! Second differences of the field `w`, and its growth away from the inclusion. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

/-- `w` is continuous, zero in `Ω`, and `Δw = ∂₃χ_Ω` in the sense of distributions. -/
structure Sys (Ω : Set V) (w : V → ℝ) : Prop where
  meas : MeasurableSet Ω
  cont : Continuous w
  zero : ∀ x ∈ Ω, w x = 0
  eqn : ∀ φ, Test φ → ∫ z, w z * El 1 φ z = -∫ z in Ω, pd 2 φ z

theorem one_pos' : ∀ j, 0 < (1 : V) j := fun _ => one_pos
@[irreducible] def g3 : V → ℝ := pd 2 (Psi 1)
theorem g3_eq : pd 2 (Psi 1) = g3 := by unfold g3; rfl
theorem g3_test : Test g3 := g3_eq ▸ (Psi_test one_pos').pd 2

theorem scale_int (φ : V → ℝ) (x : V) {r : ℝ} (hr : 0 < r) :
    ∫ z, r⁻¹^3 * φ (r⁻¹ • (z - x)) = ∫ y, φ y := by
  rw [integral_const_mul]
  have h1 := integral_sub_right_eq_self (μ := (volume : Measure V)) (fun z => φ (r⁻¹ • z)) x
  have h2 := Measure.integral_comp_smul (volume : Measure V) φ r⁻¹
  have hd : Module.finrank ℝ V = 3 := by simp
  rw [h1, h2, hd, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem Sys.deriv {Ω : Set V} {w : V → ℝ} (h : Sys Ω w) (x : V) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (W 1 w x) (∫ z in Ω, r⁻¹^3 * tr g3 r x z) r := by
  refine (W_deriv one_pos' h.cont.locallyIntegrable x hr).congr_deriv ?_
  rw [h.eqn _ ((Psi_test one_pos').tr hr.ne' x)]
  simp only [pd_tr (Psi_test one_pos').smooth, g3_eq, mul_neg, neg_neg]
  rw [← integral_const_mul]
  congr 1; ext z; ring

/-- first difference between the average and the value -/
theorem Sys.avg {Ω : Set V} {w : V → ℝ} (h : Sys Ω w) (x : V) {r : ℝ} (hr : 0 < r) :
    |W 1 w x r - Z 1 * w x| ≤ (∫ y, |g3 y|) * r := by
  set C := ∫ y, |g3 y| with hC
  have hd : ∀ t ∈ Ioi (0:ℝ), ‖∫ z in Ω, t⁻¹^3 * tr g3 t x z‖ ≤ C := by
    intro t ht
    have ht' : 0 < t := ht
    have hi : Integrable (fun z => t⁻¹^3 * tr g3 t x z) :=
      ((g3_test.tr ht'.ne' x).integrable).const_mul _
    calc _ ≤ ∫ z in Ω, ‖t⁻¹^3 * tr g3 t x z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖t⁻¹^3 * tr g3 t x z‖ :=
        setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫ z, t⁻¹^3 * (fun y => |g3 y|) (t⁻¹ • (z - x)) := by
        congr 1; ext z
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]; rfl
      _ = C := scale_int (fun y => |g3 y|) x ht'
  have hs : ∀ s, 0 < s → |W 1 w x r - W 1 w x s| ≤ C * |r - s| := by
    intro s hs
    have := (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := W 1 w x) (fun t ht => (h.deriv x ht).hasDerivWithinAt) hd (show s ∈ Ioi (0:ℝ) from hs)
      (show r ∈ Ioi (0:ℝ) from hr)
    simpa [Real.norm_eq_abs] using this
  have hlim : Tendsto (W 1 w x) (𝓝[>] 0) (𝓝 (Z 1 * w x)) := by
    obtain ⟨C', B, hC', hB, hbd⟩ := compact_bound (eta_test one_pos').smooth.continuous (eta_test one_pos').cpt
    have hc : Continuous fun r : ℝ => ∫ y, w (x + r • y) * eta 1 y := by
      have h2 := continuous_parametric_integral_of_continuous (μ := (volume : Measure V))
        (f := fun (r : ℝ) (y : V) => w (x + r • y) * eta 1 y)
        (((h.cont.comp (by fun_prop : Continuous fun p : ℝ × V => x + p.1 • p.2))).mul
          ((eta_test one_pos').smooth.continuous.comp continuous_snd))
        (isCompact_closedBall (0:V) B)
      refine h2.congr fun r => ?_
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [mem_closedBall_zero_iff, not_le] at hy
      rw [(hbd y).2 hy, mul_zero]
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [zero_smul, add_zero, integral_const_mul] at h0
    rw [mul_comm]
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (W_eq 1 w x ht).symm
  have h1 : Tendsto (fun s => |W 1 w x r - W 1 w x s|) (𝓝[>] 0) (𝓝 |W 1 w x r - Z 1 * w x|) :=
    (tendsto_const_nhds.sub hlim).abs
  have h2 : Tendsto (fun s : ℝ => C * |r - s|) (𝓝[>] 0) (𝓝 (C * r)) := by
    have : Continuous fun s : ℝ => C * |r - s| := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [abs_of_pos hr] using this
  exact le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [self_mem_nhdsWithin] with s hs' using hs s hs')

/-- second differences of a test function -/
theorem second_diff {φ : V → ℝ} (h : Test φ) :
    ∃ C, 0 ≤ C ∧ ∀ u k, |φ (u + k) + φ (u - k) - 2 * φ u| ≤ C * ‖k‖^2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := h.smooth.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := h1.lipschitzWith_of_hasCompactSupport (h.cpt.fderiv ℝ) (by simp)
  refine ⟨2*C, by positivity, fun u k => ?_⟩
  let F : V → ℝ := fun v => φ (u + v) + φ (u - v)
  have hd : ∀ v, HasFDerivAt F (fderiv ℝ φ (u+v) - fderiv ℝ φ (u-v)) v := by
    intro v
    have d := h.smooth.differentiable (by simp)
    have a := (d (u+v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_add u)
    have b := (d (u-v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_sub u)
    have := a.add b
    refine this.congr_fderiv ?_
    ext y; simp [sub_eq_add_neg]
  have hb : ∀ v ∈ Metric.closedBall (0:V) ‖k‖, ‖fderiv ℝ φ (u+v) - fderiv ℝ φ (u-v)‖ ≤ 2*C*‖k‖ := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    have := hC.dist_le_mul (u+v) (u-v)
    rw [dist_eq_norm, dist_eq_norm, show u + v - (u - v) = (2:ℝ) • v by rw [two_smul]; abel,
      norm_smul] at this
    norm_num at this
    calc _ ≤ C*(2*‖v‖) := this
      _ ≤ C*(2*‖k‖) := by gcongr
      _ = _ := by ring
  have := (convex_closedBall (0:V) ‖k‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (x := 0) (y := k) (fun v _ => (hd v).hasFDerivWithinAt) hb (by simp) (show k ∈ Metric.closedBall (0:V) ‖k‖ by simp)
  simp only [F, add_zero, sub_zero, Real.norm_eq_abs] at this
  rw [show φ (u + k) + φ (u - k) - 2 * φ u = φ (u + k) + φ (u - k) - (φ u + φ u) by ring]
  exact this.trans (le_of_eq (by ring))

theorem second_int {φ : V → ℝ} (h : Test φ) :
    ∃ C, 0 ≤ C ∧ ∀ k : V, ‖k‖ ≤ 1 →
      Integrable (fun u => |φ (u + k) + φ (u - k) - 2 * φ u|) ∧
      ∫ u, |φ (u + k) + φ (u - k) - 2 * φ u| ≤ C * ‖k‖^2 := by
  obtain ⟨C, hC, hb⟩ := second_diff h
  obtain ⟨C', B, hC', hB, hbd⟩ := compact_bound h.smooth.continuous h.cpt
  let K := Metric.closedBall (0:V) (B+1)
  have hK : volume K ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hc : Continuous φ := h.smooth.continuous
  refine ⟨C * volume.real K, by positivity, fun k hk => ?_⟩
  have h0 : ∀ u, u ∉ K → |φ (u + k) + φ (u - k) - 2 * φ u| = 0 := by
    intro u hu
    rw [mem_closedBall_zero_iff, not_le] at hu
    have a := norm_sub_norm_le u (-k)
    have b := norm_sub_norm_le u k
    rw [norm_neg, sub_neg_eq_add] at a
    rw [(hbd (u+k)).2 (by linarith), (hbd (u-k)).2 (by linarith), (hbd u).2 (by linarith)]
    simp
  constructor
  · apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact HasCompactSupport.intro (isCompact_closedBall _ _) h0
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K)
      (f := fun u => |φ (u + k) + φ (u - k) - 2 * φ u|) (C := C*‖k‖^2) hK.lt_top
      (fun u _ => by rw [Real.norm_eq_abs, abs_abs]; exact hb u k)
    calc _ ≤ _ := le_abs_self _
      _ ≤ C*‖k‖^2 * volume.real K := this
      _ = _ := by ring

theorem tr_second (φ : V → ℝ) {t : ℝ} (x h z : V) :
    tr φ t (x+h) z + tr φ t (x-h) z - 2 * tr φ t x z =
      (fun u => φ (u + t⁻¹ • h) + φ (u - t⁻¹ • h) - 2 * φ u) (t⁻¹ • (z - x)) := by
  unfold tr
  rw [show z - (x+h) = (z - x) - h by abel, show z - (x-h) = (z-x) + h by abel, smul_sub, smul_add]
  ring

set_option maxHeartbeats 1000000 in
/-- `w` is locally of Zygmund class. -/
theorem Sys.zygmund {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (ρ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x h : V, ‖x‖ ≤ ρ → ‖h‖ ≤ 1 →
      |w (x+h) + w (x-h) - 2 * w x| ≤ C * ‖h‖ := by
  obtain ⟨C3, hC3, h3⟩ := second_int g3_test
  obtain ⟨C4, hC4, h4⟩ := second_int (eta_test one_pos')
  obtain ⟨C', B, hC', hB, hbd⟩ := compact_bound (eta_test one_pos').smooth.continuous (eta_test one_pos').cpt
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0:V) (ρ+B+1)).exists_bound_of_continuousOn H.cont.continuousOn
  set C1 := ∫ y, |g3 y| with hC1
  have hC10 : 0 ≤ C1 := integral_nonneg fun _ => abs_nonneg _
  have hZ : 0 < Z 1 := Z_pos one_pos'
  let m' := max m 0
  refine ⟨(m'*C4 + C3 + 4*C1)/Z 1, by positivity, fun x h hx hh => ?_⟩
  rcases (norm_nonneg h).eq_or_lt with h0 | hr
  · have : h = 0 := norm_eq_zero.mp h0.symm
    subst this
    have : w x + w x - 2 * w x = 0 := by ring
    simp [this]
  set r := ‖h‖ with hrd
  let S : ℝ → ℝ := fun t => W 1 w (x+h) t + W 1 w (x-h) t - 2 * W 1 w x t
  have hS : ∀ t, 0 < t → ∃ S', HasDerivAt S S' t ∧ (r ≤ t → |S'| ≤ C3*r^2/t^2) := by
    intro t ht
    refine ⟨_, ((H.deriv (x+h) ht).add (H.deriv (x-h) ht)).sub ((H.deriv x ht).const_mul 2), ?_⟩
    intro hrt
    have hi (x : V) : Integrable (fun z => t⁻¹^3 * tr g3 t x z) :=
      ((g3_test.tr ht.ne' x).integrable).const_mul _
    have hk : ‖t⁻¹ • h‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div]
      exact (div_le_one ht).mpr hrt
    obtain ⟨-, b⟩ := h3 _ hk
    have hi3 : Integrable (fun z => t⁻¹^3 * tr g3 t (x+h) z + t⁻¹^3 * tr g3 t (x-h) z -
        2 * (t⁻¹^3 * tr g3 t x z)) := ((hi (x+h)).add (hi (x-h))).sub ((hi x).const_mul 2)
    have e : (∫ z in Ω, t⁻¹^3 * tr g3 t (x+h) z) + (∫ z in Ω, t⁻¹^3 * tr g3 t (x-h) z) -
        2 * ∫ z in Ω, t⁻¹^3 * tr g3 t x z =
        ∫ z in Ω, (t⁻¹^3 * tr g3 t (x+h) z + t⁻¹^3 * tr g3 t (x-h) z -
          2 * (t⁻¹^3 * tr g3 t x z)) := by
      have i1 := (hi (x+h)).integrableOn (s := Ω)
      have i2 := (hi (x-h)).integrableOn (s := Ω)
      have i3 := ((hi x).const_mul 2).integrableOn (s := Ω)
      have q1 := integral_sub (i1.add i2) i3
      have q2 := integral_add i1 i2
      have q3 := integral_const_mul (μ := volume.restrict Ω) (2:ℝ) (fun z => t⁻¹^3 * tr g3 t x z)
      simp only [Pi.add_apply] at q1
      rw [q1, q2, q3]
    rw [e]
    calc _ ≤ ∫ z in Ω, ‖t⁻¹^3 * tr g3 t (x+h) z + t⁻¹^3 * tr g3 t (x-h) z -
          2 * (t⁻¹^3 * tr g3 t x z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖t⁻¹^3 * tr g3 t (x+h) z + t⁻¹^3 * tr g3 t (x-h) z -
          2 * (t⁻¹^3 * tr g3 t x z)‖ :=
        setIntegral_le_integral hi3.norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫ z, t⁻¹^3 * (fun u => |g3 (u + t⁻¹ • h) + g3 (u - t⁻¹ • h) - 2 * g3 u|)
            (t⁻¹ • (z - x)) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change ‖_‖ = t⁻¹^3 * |(fun u => g3 (u + t⁻¹ • h) + g3 (u - t⁻¹ • h) - 2 * g3 u) (t⁻¹ • (z - x))|
        rw [Real.norm_eq_abs, show t⁻¹^3 * tr g3 t (x+h) z + t⁻¹^3 * tr g3 t (x-h) z - 2 * (t⁻¹^3 * tr g3 t x z) =
          t⁻¹^3 * (tr g3 t (x+h) z + tr g3 t (x-h) z - 2 * tr g3 t x z) by ring, tr_second,
          abs_mul, abs_of_pos (show 0 < t⁻¹^3 by positivity)]
      _ = ∫ u, |g3 (u + t⁻¹ • h) + g3 (u - t⁻¹ • h) - 2 * g3 u| :=
        scale_int (fun u => |g3 (u + t⁻¹ • h) + g3 (u - t⁻¹ • h) - 2 * g3 u|) x ht
      _ ≤ C3 * ‖t⁻¹ • h‖^2 := b
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  choose! S' hS' hSb using hS
  have mono (σ : ℝ) (hσ : |σ| = 1) :
      MonotoneOn (fun t => σ * S t - C3*r^2 * t⁻¹) (Ici r) := by
    have hd : ∀ t ∈ Ici r, HasDerivAt (fun t => σ * S t - C3*r^2 * t⁻¹)
        (σ * S' t - C3*r^2 * (-(t^2)⁻¹)) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hr ht
      exact ((hS' t ht0).const_mul σ).sub ((hasDerivAt_inv ht0.ne').const_mul _)
    apply monotoneOn_of_deriv_nonneg (convex_Ici r)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht1 : t ∈ Ici r := interior_subset ht
    rw [(hd t ht1).deriv]
    have b := hSb t (lt_of_lt_of_le hr ht1) ht1
    have : |σ * S' t| ≤ C3*r^2/t^2 := by rwa [abs_mul, hσ, one_mul]
    have := (abs_le.mp this).1
    rw [div_eq_mul_inv] at this
    linarith
  have hS1 : |S 1| ≤ m'*C4*r := by
    have hw : ∀ x', ‖x'‖ ≤ ρ + 1 → ∀ z, w z * (1⁻¹^3 * tr (eta 1) 1 x' z) = w z * tr (eta 1) 1 x' z := by
      intro x' _ z; simp
    obtain ⟨i4, b4⟩ := h4 h hh
    have hi (x : V) : Integrable (fun z => w z * ((1:ℝ)⁻¹^3 * tr (eta 1) 1 x z)) := by
      have ht := (eta_test one_pos').tr one_ne_zero x
      exact mul_tr_integrable H.cont.locallyIntegrable (ht.smooth.continuous.const_mul _) ht.cpt.mul_left
    have e : S 1 = ∫ z, w z * (fun u => eta 1 (u + h) + eta 1 (u - h) - 2 * eta 1 u) (z - x) := by
      simp only [S, W]
      have q1 := integral_sub ((hi (x+h)).add (hi (x-h))) ((hi x).const_mul 2)
      have q2 := integral_add (hi (x+h)) (hi (x-h))
      have q3 := integral_const_mul (μ := (volume : Measure V)) (2:ℝ)
        (fun z => w z * ((1:ℝ)⁻¹^3 * tr (eta 1) 1 x z))
      simp only [Pi.add_apply] at q1
      rw [← q3, ← q2, ← q1]
      congr 1; ext z
      have := tr_second (eta 1) (t := 1) x h z
      simp only [inv_one, one_smul] at this
      rw [← this]; simp; ring
    rw [e]
    calc _ ≤ ∫ z, ‖w z * (fun u => eta 1 (u + h) + eta 1 (u - h) - 2 * eta 1 u) (z - x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, m' * |eta 1 ((z - x) + h) + eta 1 ((z - x) - h) - 2 * eta 1 (z - x)| := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((i4.comp_sub_right x).const_mul m')
          refine Eventually.of_forall fun z => ?_
          change ‖_‖ ≤ _
          rw [norm_mul]
          by_cases hz : ‖z‖ ≤ ρ+B+1
          · have := (hm z (by simpa using hz)).trans (le_max_left m 0)
            simp only [Real.norm_eq_abs] at this ⊢
            gcongr
          · rw [not_le] at hz
            have e1 : B + 1 < ‖z - x‖ := by have := norm_sub_norm_le z x; linarith
            have a := norm_sub_norm_le (z-x) (-h)
            have b := norm_sub_norm_le (z-x) h
            rw [norm_neg, sub_neg_eq_add] at a
            simp only [(hbd (z-x+h)).2 (by linarith), (hbd (z-x-h)).2 (by linarith),
              (hbd (z-x)).2 (by linarith)]
            simp
      _ = m' * ∫ u, |eta 1 (u + h) + eta 1 (u - h) - 2 * eta 1 u| := by
          rw [integral_const_mul]
          congr 1
          exact integral_sub_right_eq_self
            (fun u => |eta 1 (u + h) + eta 1 (u - h) - 2 * eta 1 u|) x
      _ ≤ m' * (C4 * ‖h‖^2) := by gcongr
      _ ≤ m' * (C4 * r) := by
          gcongr
          nlinarith
      _ = _ := by ring
  have hSr : |S r| ≤ m'*C4*r + C3*r := by
    have a := mono 1 (by simp) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
    have b := mono (-1) (by simp) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
    simp only [inv_one, mul_one] at a b
    have e : C3*r^2*r⁻¹ = C3*r := by field_simp
    rw [e] at a b
    have q : 0 ≤ C3*r^2 := by positivity
    have := abs_le.mp hS1
    rw [abs_le]; constructor <;> linarith
  have a1 := abs_le.mp (H.avg (x+h) hr)
  have a2 := abs_le.mp (H.avg (x-h) hr)
  have a3 := abs_le.mp (H.avg x hr)
  have a4 := abs_le.mp hSr
  simp only [S] at a4
  have e : |w (x+h) + w (x-h) - 2 * w x| * Z 1 = |(w (x+h) + w (x-h) - 2 * w x) * Z 1| := by
    rw [abs_mul, abs_of_pos hZ]
  rw [div_mul_eq_mul_div, le_div_iff₀ hZ, e, abs_le]
  constructor <;> nlinarith

end OpenRange
