import Zyg

/-! Linear growth of `w` at the boundary, and the mean value property outside the inclusion. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

/-- Interior balls of proportional size at every boundary point. -/
def InnerBall (Ω : Set V) : Prop :=
  ∃ κ r₀ : ℝ, 0 < κ ∧ 0 < r₀ ∧ ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ →
    ∃ y, ‖y - x‖ ≤ r ∧ ∀ z, ‖z - y‖ < κ * r → z ∈ Ω

theorem Sys.zero_closure {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) {x : V} (hx : x ∈ closure Ω) :
    w x = 0 :=
  closure_minimal (fun x hx => H.zero x hx) (isClosed_eq H.cont continuous_const) hx

theorem Sys.growth {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (hb : Bornology.IsBounded Ω)
    (hI : InnerBall Ω) : ∃ K r₁ : ℝ, 0 ≤ K ∧ 0 < r₁ ∧ ∀ x₀ ∈ frontier Ω, ∀ x,
      ‖x - x₀‖ ≤ r₁ → |w x| ≤ K * ‖x - x₀‖ := by
  obtain ⟨κ, r₀, hκ, hr₀, hI⟩ := hI
  obtain ⟨ρ, hρ⟩ := hb.closure.subset_closedBall 0
  obtain ⟨C, hC, hz⟩ := H.zygmund (ρ + 3)
  obtain ⟨n, hn⟩ := exists_nat_gt (2/κ)
  have hn2 : 2/κ < 2^n := hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
  refine ⟨2^n*(2*C), min r₀ (1/2), by positivity, by positivity, fun x₀ hx₀ x hx => ?_⟩
  have hw0 := H.zero_closure hx₀.1
  rcases (norm_nonneg (x-x₀)).eq_or_lt with h0 | hr
  · have : x = x₀ := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [this, hw0]; simp
  set r := ‖x - x₀‖ with hrd
  have hr1 : r ≤ r₀ := hx.trans (min_le_left _ _)
  have hr2 : r ≤ 1/2 := hx.trans (min_le_right _ _)
  obtain ⟨y, hy, hyb⟩ := hI x₀ hx₀ r hr hr1
  have hwy : w y = 0 := H.zero y (hyb y (by simpa using by positivity))
  let v := x - y
  have hv : ‖v‖ ≤ 2*r := by
    calc ‖v‖ = ‖(x - x₀) - (y - x₀)‖ := by simp [v]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2*r := by linarith
  have hx0n : ‖x₀‖ ≤ ρ := by simpa using hρ hx₀.1
  have hyn : ‖y‖ ≤ ρ + 1 := by
    have := norm_sub_norm_le y x₀; linarith
  have key : ∀ m : ℕ, m ≤ n → |w (y + ((2:ℝ)^m/2^n) • v)| ≤ (2^m - 1)*(2*C*r) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : y + ((2:ℝ)^0/2^n) • v ∈ Ω := by
        apply hyb
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          pow_zero, one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hκ).mp hn2
        nlinarith
      rw [H.zero _ this]; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      let h := ((2:ℝ)^m/2^n) • v
      have hl : (2:ℝ)^m/2^n ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hh : ‖h‖ ≤ 2*r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        calc _ ≤ 1 * ‖v‖ := by gcongr
          _ ≤ _ := by linarith
      have h2 := hz (y + h) h (by have := norm_add_le y h; linarith) (by linarith)
      rw [add_sub_cancel_right, hwy] at h2
      have e : y + ((2:ℝ)^(m+1)/2^n) • v = y + h + h := by
        simp only [h]
        rw [add_assoc, ← add_smul]; congr 2; ring
      rw [e]
      have h3 := abs_le.mp h1
      have h4 := abs_le.mp h2
      have h5 : C*‖h‖ ≤ C*(2*r) := by gcongr
      rw [abs_le, pow_succ]
      constructor <;> nlinarith
  have h := key n le_rfl
  rw [div_self (by positivity), one_smul, show y + v = x by simp [v]] at h
  have : 0 ≤ 2*C*r := by positivity
  nlinarith

@[irreducible] def e3 : V → ℝ := pd 2 (eta 1)
theorem e3_eq : pd 2 (eta 1) = e3 := by unfold e3; rfl
theorem e3_test : Test e3 := e3_eq ▸ (eta_test one_pos').pd 2

/-- A common bound for the supports of the bumps. -/
theorem supp_bound : ∃ B : ℝ, 0 < B ∧ ∀ z : V, B ≤ ‖z‖ → eta 1 z = 0 ∧ g3 z = 0 ∧ e3 z = 0 := by
  obtain ⟨_, B1, _, h1, b1⟩ := compact_bound (eta_test one_pos').smooth.continuous (eta_test one_pos').cpt
  obtain ⟨_, B2, _, h2, b2⟩ := compact_bound g3_test.smooth.continuous g3_test.cpt
  obtain ⟨_, B3, _, h3, b3⟩ := compact_bound e3_test.smooth.continuous e3_test.cpt
  exact ⟨B1+B2+B3+1, by positivity, fun z hz =>
    ⟨(b1 z).2 (by linarith), (b2 z).2 (by linarith), (b3 z).2 (by linarith)⟩⟩

def BB : ℝ := supp_bound.choose
theorem BB_pos : 0 < BB := supp_bound.choose_spec.1
theorem BB_eta {z : V} (h : BB ≤ ‖z‖) : eta 1 z = 0 := (supp_bound.choose_spec.2 z h).1
theorem BB_g3 {z : V} (h : BB ≤ ‖z‖) : g3 z = 0 := (supp_bound.choose_spec.2 z h).2.1
theorem BB_e3 {z : V} (h : BB ≤ ‖z‖) : e3 z = 0 := (supp_bound.choose_spec.2 z h).2.2

theorem tr_zero {φ : V → ℝ} (h : ∀ z : V, BB ≤ ‖z‖ → φ z = 0) {t : ℝ} (ht : 0 < t) {x z : V}
    (hz : BB * t ≤ ‖z - x‖) : tr φ t x z = 0 := by
  apply h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div, le_div_iff₀ ht]
  exact hz

/-- Mean value property away from `Ω`. -/
theorem Sys.mean {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) {x : V} {s t : ℝ}
    (hs : ∀ z, ‖z - x‖ < s → z ∉ Ω) (ht : 0 < t) (hts : BB * t ≤ s) :
    W 1 w x t = Z 1 * w x := by
  have hd : ∀ τ ∈ Ioc (0:ℝ) t, HasDerivAt (W 1 w x) 0 τ := by
    intro τ hτ
    refine (H.deriv x hτ.1).congr_deriv ?_
    refine (setIntegral_congr_fun H.meas fun z hz => ?_).trans (integral_zero _ _)
    have h1 : s ≤ ‖z - x‖ := not_lt.mp fun h => hs z h hz
    have : tr g3 τ x z = 0 := by
      apply BB_g3
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ.1), inv_mul_eq_div,
        le_div_iff₀ hτ.1]
      have := mul_le_mul_of_nonneg_left hτ.2 BB_pos.le
      linarith
    simp only [this, mul_zero]
  have hc : ∀ τ ∈ Ioc (0:ℝ) t, W 1 w x t = W 1 w x τ := by
    intro τ hτ
    have := (convex_Ioc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := W 1 w x) (fun u hu => (hd u hu).hasDerivWithinAt) (fun u _ => by simp) hτ
      (show t ∈ Ioc (0:ℝ) t from ⟨ht, le_rfl⟩)
    rw [zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hC : 0 ≤ ∫ y, |g3 y| := integral_nonneg fun _ => abs_nonneg _
  have : ∀ e > 0, |W 1 w x t - Z 1 * w x| ≤ e := by
    intro e he
    let τ := min t (e/((∫ y, |g3 y|)+1))
    have hτ : 0 < τ := by positivity
    rw [hc τ ⟨hτ, min_le_left _ _⟩]
    refine (H.avg x hτ).trans ?_
    calc _ ≤ (∫ y, |g3 y|) * (e/((∫ y, |g3 y|)+1)) := by gcongr; exact min_le_right _ _
      _ ≤ ((∫ y, |g3 y|)+1) * (e/((∫ y, |g3 y|)+1)) := by gcongr; linarith
      _ = e := by field_simp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun e he => by
    simpa using this e he))

end OpenRange
