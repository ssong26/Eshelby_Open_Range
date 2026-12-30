import Rot
import Link

/-! Averages of subharmonic functions over confocal ellipsoids increase with the ellipsoid.
    This replaces the comparison function of the paper (Lemma 5.3). -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R)

/-- continuous and subharmonic in the weak sense -/
structure Subh (T : V → ℝ) : Prop where
  cont : Continuous T
  sub : ∀ φ, Test φ → (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, T x * El 1 φ x

structure Bump (N : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ N
  zero : ∀ s, 1 ≤ s → N s = 0
  anti : ∀ s, deriv N s ≤ 0

theorem Bump.nonneg {N : ℝ → ℝ} (h : Bump N) (s : ℝ) : 0 ≤ N s := by
  have : Antitone N := antitone_of_deriv_nonpos (h.smooth.differentiable (by simp)) h.anti
  rw [← h.zero (max s 1) (le_max_right _ _)]; exact this (le_max_left _ _)
theorem Bump.d_smooth {N : ℝ → ℝ} (h : Bump N) : ContDiff ℝ ∞ (deriv N) :=
  ((contDiff_infty_iff_deriv (f := N)).mp h.smooth).2
theorem Bump.dd_smooth {N : ℝ → ℝ} (h : Bump N) : ContDiff ℝ ∞ (deriv (deriv N)) :=
  ((contDiff_infty_iff_deriv (f := deriv N)).mp h.d_smooth).2
theorem Bump.d_zero {N : ℝ → ℝ} (h : Bump N) {s : ℝ} (hs : 1 < s) : deriv N s = 0 := by
  have : N =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds hs] with t ht using h.zero t ht.le
  rw [this.deriv_eq]; simp
theorem Bump.dd_zero {N : ℝ → ℝ} (h : Bump N) {s : ℝ} (hs : 1 < s) : deriv (deriv N) s = 0 := by
  have : deriv N =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds hs] with t ht using h.d_zero ht
  rw [this.deriv_eq]; simp

theorem qa_line (a x : V) (j : Fin 3) (t : ℝ) :
    qa a (x + t • Pi.single j 1) = qa a x + t*(2*x j/a j) + t^2*(a j)⁻¹ := by
  unfold qa
  fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

theorem qa_line_d (a x : V) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => qa a (x + t • Pi.single j 1)) (2*x j/a j) 0 := by
  simp only [qa_line]
  have := (((hasDerivAt_id (0:ℝ)).mul_const (2*x j/a j)).const_add (qa a x)).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (a j)⁻¹)
  refine HasDerivAt.congr_deriv (f := fun t => _) this ?_
  simp

theorem comp_line {N : ℝ → ℝ} (hN : ContDiff ℝ ∞ N) (a x : V) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => N (qa a (x + t • Pi.single j 1))) (deriv N (qa a x) * (2*x j/a j)) 0 := by
  have h1 : HasDerivAt N (deriv N (qa a x)) (qa a (x + (0:ℝ) • Pi.single j 1)) := by
    rw [zero_smul, add_zero]; exact (hN.differentiable (by simp) _).hasDerivAt
  exact HasDerivAt.comp (h₂ := N) (h := fun t : ℝ => qa a (x + t • Pi.single j 1)) (0:ℝ) h1 (qa_line_d a x j)

theorem pd_N {N : ℝ → ℝ} (hN : ContDiff ℝ ∞ N) (a : V) (j : Fin 3) :
    pd j (fun x => N (qa a x)) = fun x => deriv N (qa a x) * (2*x j/a j) :=
  funext fun x => pd_line (hN.comp (qa_smooth a)) j x (comp_line hN a x j)

theorem El_N {N : ℝ → ℝ} (h : Bump N) (a x : V) : El 1 (fun x => N (qa a x)) x =
    ∑ j, (deriv (deriv N) (qa a x) * (2*x j/a j)^2 + deriv N (qa a x) * (2/a j)) := by
  unfold El
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.one_apply, one_mul]
  have hs : ContDiff ℝ ∞ (pd j (fun x => N (qa a x))) := pd_smooth (h.smooth.comp (qa_smooth a)) j
  apply pd_line hs
  rw [pd_N h.smooth a j]
  have h1 := comp_line h.d_smooth a x j
  have h2 : HasDerivAt (fun t : ℝ => 2*(x + t • (Pi.single j 1 : V)) j/a j) (2/a j) 0 := by
    have : (fun t : ℝ => 2*(x + t • (Pi.single j 1 : V)) j/a j) = fun t => 2*x j/a j + t*(2/a j) := by
      ext t; simp; ring
    rw [this]; simpa using ((hasDerivAt_id (0:ℝ)).mul_const (2/a j)).const_add (2*x j/a j)
  refine HasDerivAt.congr_deriv (f := fun t => _) (h1.mul h2) ?_
  simp only [zero_smul, add_zero]; ring

/-! ### the family -/
def sh (l : V) (u : ℝ) : V := fun j => l j + u
def Pr (l : V) (u : ℝ) : ℝ := (l 0 + u)*(l 1 + u)*(l 2 + u)
/-- value of `∂_u` of the kernel -/
def KD (N : ℝ → ℝ) (l : V) (u : ℝ) (x : V) : ℝ :=
  1/4*(Real.sqrt (Pr l u))⁻¹ * ∑ j, (deriv (deriv N) (qa (sh l u) x) * (2*x j/(l j + u))^2 +
    deriv N (qa (sh l u) x) * (2/(l j + u)))

theorem kern_d {N : ℝ → ℝ} (h : Bump N) {l : V} {u : ℝ} (hu : ∀ j, 0 < l j + u) (x : V) :
    HasDerivAt (fun u => (Real.sqrt (Pr l u))⁻¹ * -deriv N (qa (sh l u) x)) (KD N l u x) u := by
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  have hP : 0 < Pr l u := by unfold Pr; positivity
  have hl : ∀ j, HasDerivAt (fun u => l j + u) 1 u := fun j => (hasDerivAt_id u).const_add (l j)
  have dP : HasDerivAt (Pr l) ((1*(l 1+u) + (l 0+u)*1)*(l 2+u) + (l 0+u)*(l 1+u)*1) u :=
    ((hl 0).mul (hl 1)).mul (hl 2)
  have dS := (dP.sqrt hP.ne').inv (Real.sqrt_pos.mpr hP).ne'
  have dq : HasDerivAt (fun u => qa (sh l u) x) (∑ j, -(x j)^2/(l j+u)^2) u := by
    unfold qa sh
    refine HasDerivAt.fun_sum fun j _ => ?_
    have := ((hl j).inv (hu j).ne').const_mul ((x j)^2)
    refine HasDerivAt.congr_deriv (f := fun u => _) (this.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)) ?_
    · simp [div_eq_mul_inv]
    · ring
  have dN : HasDerivAt (deriv N) (deriv (deriv N) (qa (sh l u) x)) (qa (sh l u) x) :=
    (h.d_smooth.differentiable (by simp) _).hasDerivAt
  have key := dS.mul (HasDerivAt.comp (h₂ := deriv N) (h := fun u => qa (sh l u) x) u dN dq).neg
  refine HasDerivAt.congr_deriv (f := fun u => _) key ?_
  unfold KD
  simp only [Fin.sum_univ_three, Pi.inv_apply, Pi.neg_apply, Function.comp_apply]
  have hsq : (Real.sqrt (Pr l u))^2 = Pr l u := Real.sq_sqrt hP.le
  have hs : 0 < Real.sqrt (Pr l u) := Real.sqrt_pos.mpr hP
  rw [hsq]
  generalize Real.sqrt (Pr l u) = s at *
  unfold Pr
  generalize deriv (deriv N) (qa (sh l u) x) = n2
  generalize deriv N (qa (sh l u) x) = n1
  field_simp
  ring

theorem qa_mono {a b : V} (ha : ∀ j, 0 < a j) (h : ∀ j, a j ≤ b j) (x : V) : qa b x ≤ qa a x := by
  unfold qa
  refine Finset.sum_le_sum fun j _ => ?_
  have := ha j
  gcongr; exact h j

/-- the weighted average, in coordinates of the unit ball -/
def JJ (T : V → ℝ) (N : ℝ → ℝ) (l : V) (u : ℝ) : ℝ :=
  ∫ z : V, T (fun j => Real.sqrt (l j + u) * z j) * -deriv N (sq z)

theorem sq_qa (z : V) : sq z = qa 1 z := by unfold sq qa; simp

theorem JJ_eq (T : V → ℝ) (N : ℝ → ℝ) {l : V} {u : ℝ} (hu : ∀ j, 0 < l j + u) :
    JJ T N l u = ∫ y, T y * ((Real.sqrt (Pr l u))⁻¹ * -deriv N (qa (sh l u) y)) := by
  let D : V := fun j => Real.sqrt (l j + u)
  have hD : ∀ j, 0 < D j := fun j => Real.sqrt_pos.mpr (hu j)
  have hdet : (diagonal D).det = Real.sqrt (Pr l u) := by
    rw [det_diagonal, Fin.prod_univ_three]; unfold Pr
    rw [Real.sqrt_mul (mul_nonneg (hu 0).le (hu 1).le), Real.sqrt_mul (hu 0).le]
  have hP : 0 < Pr l u := by have := hu 0; have := hu 1; have := hu 2; unfold Pr; positivity
  have hs : 0 < Real.sqrt (Pr l u) := Real.sqrt_pos.mpr hP
  have := mat_int (A := diagonal D) (by rw [hdet]; exact hs.ne') (fun y => T y * -deriv N (qa (sh l u) y))
  rw [hdet, abs_of_pos hs, ← integral_const_mul] at this
  unfold JJ
  refine Eq.trans ?_ (this.trans ?_)
  · congr 1; ext z
    have e : (diagonal D) *ᵥ z = fun j => Real.sqrt (l j + u) * z j := by ext j; rw [mulVec_diagonal]
    have e2 : qa (sh l u) (fun j => Real.sqrt (l j + u) * z j) = sq z := by
      unfold qa sq sh
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hu j).le]; have := (hu j).ne'; field_simp
    rw [e, e2]
  · congr 1; ext y; ring

theorem JJ_cont {T : V → ℝ} (hT : Continuous T) {N : ℝ → ℝ} (h : Bump N) (l : V) : Continuous (JJ T N l) := by
  have hK := qa_cpt (a := 1) (fun j => one_pos)
  have e : ∀ u, JJ T N l u = ∫ z in {z : V | qa 1 z ≤ 1}, T (fun j => Real.sqrt (l j + u) * z j) * -deriv N (sq z) := by
    intro u; unfold JJ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    rw [sq_qa, h.d_zero (not_le.mp hz), neg_zero, mul_zero]
  rw [funext e]
  have hc := h.d_smooth.continuous
  have hq : Continuous sq := by unfold sq; fun_prop
  refine continuous_parametric_integral_of_continuous ?_ hK
  unfold Function.uncurry
  refine Continuous.mul (hT.comp ?_) (hc.comp (hq.comp continuous_snd)).neg
  fun_prop

theorem KD_contOn {T : V → ℝ} (hT : Continuous T) {N : ℝ → ℝ} (h : Bump N) (K : Set V) {l : V} {u ε : ℝ}
    (hεl : ∀ j, 0 < l j + (u - ε)) :
    ContinuousOn (fun p : ℝ × V => T p.2 * KD N l p.1 p.2) (Icc (u-ε) (u+ε) ×ˢ K) := by
  have hd := h.d_smooth.continuous
  have hdd := h.dd_smooth.continuous
  have hne : ∀ p ∈ Icc (u-ε) (u+ε) ×ˢ K, ∀ j, l j + p.1 ≠ 0 := by
    intro p hp j; have := hεl j; have := hp.1.1; exact ne_of_gt (by linarith)
  have hq : ContinuousOn (fun p : ℝ × V => qa (sh l p.1) p.2) (Icc (u-ε) (u+ε) ×ˢ K) := by
    have e : (fun p : ℝ × V => qa (sh l p.1) p.2) = fun p => ∑ j, (p.2 j)^2/(l j + p.1) := rfl
    rw [e]
    refine continuousOn_finsetSum _ fun j _ => ?_
    have n1 : ContinuousOn (fun p : ℝ × V => (p.2 j)^2) (Icc (u-ε) (u+ε) ×ˢ K) := by fun_prop
    have n2 : ContinuousOn (fun p : ℝ × V => l j + p.1) (Icc (u-ε) (u+ε) ×ˢ K) := by fun_prop
    exact n1.div n2 (fun p hp => hne p hp j)
  have hP : ContinuousOn (fun p : ℝ × V => (Real.sqrt (Pr l p.1))⁻¹) (Icc (u-ε) (u+ε) ×ˢ K) := by
    refine ContinuousOn.inv₀ (by unfold Pr; fun_prop) fun p hp => ?_
    apply ne_of_gt; apply Real.sqrt_pos.mpr
    have hh : ∀ j, 0 < l j + p.1 := fun j => by have := hεl j; have := hp.1.1; linarith
    have := hh 0; have := hh 1; have := hh 2
    unfold Pr; positivity
  have e : (fun p : ℝ × V => T p.2 * KD N l p.1 p.2) = fun p => T p.2 * (1/4*(Real.sqrt (Pr l p.1))⁻¹ *
      ∑ j, (deriv (deriv N) (qa (sh l p.1) p.2) * (2*p.2 j/(l j + p.1))^2 +
        deriv N (qa (sh l p.1) p.2) * (2/(l j + p.1)))) := rfl
  rw [e]
  have hs : ContinuousOn (fun p : ℝ × V => ∑ j, (deriv (deriv N) (qa (sh l p.1) p.2) * (2*p.2 j/(l j + p.1))^2 +
        deriv N (qa (sh l p.1) p.2) * (2/(l j + p.1)))) (Icc (u-ε) (u+ε) ×ˢ K) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    have n1 : ContinuousOn (fun p : ℝ × V => 2*p.2 j) (Icc (u-ε) (u+ε) ×ˢ K) := by fun_prop
    have n2 : ContinuousOn (fun p : ℝ × V => l j + p.1) (Icc (u-ε) (u+ε) ×ˢ K) := by fun_prop
    have n3 : ContinuousOn (fun _ : ℝ × V => (2:ℝ)) (Icc (u-ε) (u+ε) ×ˢ K) := continuousOn_const
    have m1 := n1.div n2 (fun p hp => hne p hp j)
    have m2 := n3.div n2 (fun p hp => hne p hp j)
    exact ((hdd.comp_continuousOn hq).mul (m1.pow 2)).add ((hd.comp_continuousOn hq).mul m2)
  have hT' : ContinuousOn (fun p : ℝ × V => T p.2) (Icc (u-ε) (u+ε) ×ˢ K) := by fun_prop
  exact hT'.mul ((continuousOn_const.mul hP).mul hs)

set_option maxHeartbeats 800000 in
theorem JJ_deriv {T : V → ℝ} (hT : Subh T) {N : ℝ → ℝ} (h : Bump N) {l : V} {u : ℝ} (hu : ∀ j, 0 < l j + u) :
    ∃ d, 0 ≤ d ∧ HasDerivAt (JJ T N l) d u := by
  obtain ⟨ε, hε, hεl⟩ : ∃ ε > 0, ∀ j, 0 < l j + (u - ε) := by
    let m := min (l 0 + u) (min (l 1 + u) (l 2 + u))
    have hm : 0 < m := lt_min (hu 0) (lt_min (hu 1) (hu 2))
    refine ⟨m/2, by positivity, fun j => ?_⟩
    have : m ≤ l j + u := by
      fin_cases j
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hpos : ∀ v ∈ Metric.ball u ε, ∀ j, 0 < l j + v := by
    intro v hv j
    have := hεl j
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv; linarith [hv.1]
  let K := {x : V | qa (sh l (u+ε)) x ≤ 1}
  have hK : IsCompact K := qa_cpt (fun j => by have := hu j; change 0 < l j + (u+ε); linarith)
  have hd := h.d_smooth.continuous
  have hdd := h.dd_smooth.continuous
  have hqc : ∀ v, Continuous (qa (sh l v)) := fun v => (qa_smooth _).continuous
  have hco := KD_contOn hT.cont h K hεl
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hco
  have hout : ∀ v ∈ Metric.ball u ε, ∀ x ∉ K, 1 < qa (sh l v) x := by
    intro v hv x hx
    refine (not_le.mp hx).trans_le (qa_mono (hpos v hv) (fun j => ?_) x)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
    change l j + v ≤ l j + (u+ε); linarith [hv.2]
  have hFc : ∀ v, Continuous fun x => T x * ((Real.sqrt (Pr l v))⁻¹ * -deriv N (qa (sh l v) x)) := fun v =>
    hT.cont.mul (continuous_const.mul (hd.comp (hqc v)).neg)
  have hFi : Integrable fun x => T x * ((Real.sqrt (Pr l u))⁻¹ * -deriv N (qa (sh l u) x)) := by
    refine (hFc u).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => ?_)
    rw [h.d_zero (hout u (Metric.mem_ball_self hε) x hx)]; simp
  have hKc : Continuous fun x => KD N l u x := by
    have e : (fun x => KD N l u x) = fun x => 1/4*(Real.sqrt (Pr l u))⁻¹ *
      ∑ j, (deriv (deriv N) (qa (sh l u) x) * (2*x j/(l j + u))^2 +
        deriv N (qa (sh l u) x) * (2/(l j + u))) := rfl
    rw [e]
    suffices hs : Continuous fun x => ∑ j, (deriv (deriv N) (qa (sh l u) x) * (2*x j/(l j + u))^2 +
        deriv N (qa (sh l u) x) * (2/(l j + u))) from
      continuous_const.mul hs
    refine continuous_finsetSum _ fun j _ => ?_
    have c1 : Continuous fun x => deriv (deriv N) (qa (sh l u) x) := hdd.comp (hqc u)
    have c2 : Continuous fun x => deriv N (qa (sh l u) x) := hd.comp (hqc u)
    exact (c1.mul (by fun_prop)).add (c2.mul continuous_const)
  have hKm : AEStronglyMeasurable (fun x => T x * KD N l u x) (volume : Measure V) :=
    (hT.cont.mul hKc).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V))
    (F := fun v x => T x * ((Real.sqrt (Pr l v))⁻¹ * -deriv N (qa (sh l v) x)))
    (F' := fun v x => T x * KD N l v x) (x₀ := u) (s := Metric.ball u ε) (bound := K.indicator fun _ => |C|)
    (Metric.ball_mem_nhds u hε) (Eventually.of_forall fun v => (hFc v).aestronglyMeasurable)
    hFi hKm
    (Eventually.of_forall fun x v hv => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        refine (hC (v, x) ⟨?_, hx⟩).trans (le_abs_self C)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
        constructor <;> simp only <;> linarith [hv.1, hv.2]
      · rw [indicator_of_notMem hx]
        have := hout v hv x hx
        unfold KD; rw [h.d_zero this, h.dd_zero this]; simp)
    ((integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne))
    (Eventually.of_forall fun x v hv => (kern_d h (hpos v hv) x).const_mul (T x))
  refine ⟨_, ?_, key.2.congr_of_eventuallyEq ?_⟩
  · have ht : Test (fun x => N (qa (sh l u) x)) := ⟨h.smooth.comp (qa_smooth _),
      HasCompactSupport.intro (qa_cpt (a := sh l u) hu) fun x hx => h.zero _ (not_le.mp hx).le⟩
    have h1 := hT.sub _ ht (fun x => h.nonneg _)
    have e : ∀ x, T x * KD N l u x = 1/4*(Real.sqrt (Pr l u))⁻¹ * (T x * El 1 (fun x => N (qa (sh l u) x)) x) := by
      intro x; rw [El_N h]; unfold KD; simp only [sh]; ring
    simp only [e]; rw [integral_const_mul]; positivity
  · filter_upwards [Metric.ball_mem_nhds u hε] with v hv using JJ_eq T N (hpos v hv)

theorem JJ_mono {T : V → ℝ} (hT : Subh T) {N : ℝ → ℝ} (h : Bump N) {l : V} {m : ℝ} (hm : 0 ≤ m) (hl : ∀ j, m ≤ l j) :
    JJ T N l (-m) ≤ JJ T N l 0 := by
  have hp : ∀ u ∈ interior (Icc (-m) 0), ∀ j, 0 < l j + u := by
    intro u hu j; rw [interior_Icc] at hu; have := hl j; linarith [hu.1]
  refine monotoneOn_of_deriv_nonneg (convex_Icc (-m) 0) (JJ_cont hT.cont h l).continuousOn
    (fun u hu => ?_) (fun u hu => ?_) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  · obtain ⟨d, -, hd⟩ := JJ_deriv hT h (hp u hu)
    exact hd.differentiableAt.differentiableWithinAt
  · obtain ⟨d, h0, hd⟩ := JJ_deriv hT h (hp u hu)
    rw [hd.deriv]; exact h0

/-! ### bumps that converge to the ball -/
def NN (n : ℕ) (s : ℝ) : ℝ := -∫ t in (1:ℝ)..s, Real.smoothTransition (n*(1-t))

theorem NN_deriv (n : ℕ) (s : ℝ) : HasDerivAt (NN n) (-Real.smoothTransition (n*(1-s))) s := by
  have hc : Continuous fun t : ℝ => Real.smoothTransition (n*(1-t)) := Real.smoothTransition.continuous.comp (by fun_prop)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg

theorem NN_bump (n : ℕ) : Bump (NN n) := by
  have hd : deriv (NN n) = fun s => -Real.smoothTransition (n*(1-s)) := funext fun s => (NN_deriv n s).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv, hd]
    exact ⟨fun s => (NN_deriv n s).differentiableAt, (Real.smoothTransition.contDiff.comp (by fun_prop)).neg⟩
  · intro s hs
    unfold NN
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero, neg_zero]
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith [ht.1]))
  · intro s; rw [hd]; exact neg_nonpos.mpr (Real.smoothTransition.nonneg _)

/-- Diagonal case: if `T = 0` on the limit set, then the integral over the ellipsoid is nonnegative. -/
theorem conf_diag {T : V → ℝ} (hT : Subh T) {l : V} {m : ℝ} (hm : 0 ≤ m) (hl : ∀ j, m ≤ l j)
    (h0 : ∀ z : V, sq z ≤ 1 → T (fun j => Real.sqrt (l j - m) * z j) = 0) :
    0 ≤ ∫ z in {z : V | sq z < 1}, T (fun j => Real.sqrt (l j) * z j) := by
  have h1 : ∀ n : ℕ, 0 ≤ JJ T (NN n) l 0 := by
    intro n
    refine le_trans (le_of_eq ?_) (JJ_mono hT (NN_bump n) hm hl)
    unfold JJ
    rw [eq_comm]
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero V ℝ)
    rcases le_or_gt (sq z) 1 with h | h
    · rw [show (fun j => Real.sqrt (l j + -m) * z j) = fun j => Real.sqrt (l j - m) * z j from rfl, h0 z h, zero_mul]
    · rw [(NN_bump n).d_zero h, neg_zero, mul_zero]
  have hK := qa_cpt (a := 1) (fun j => one_pos)
  have hqc : Continuous sq := by unfold sq; fun_prop
  have hTc : Continuous fun z : V => T (fun j => Real.sqrt (l j + 0) * z j) := hT.cont.comp (by fun_prop)
  have hm' : MeasurableSet {z : V | sq z < 1} := (isOpen_lt hqc continuous_const).measurableSet
  have h2 : Tendsto (fun n : ℕ => JJ T (NN n) l 0) atTop
      (𝓝 (∫ z, {z : V | sq z < 1}.indicator (fun z => T (fun j => Real.sqrt (l j + 0) * z j)) z)) := by
    unfold JJ
    refine tendsto_integral_of_dominated_convergence ({z : V | qa 1 z ≤ 1}.indicator fun z => |T (fun j => Real.sqrt (l j + 0) * z j)|) ?_ ?_ ?_ ?_
    · intro n
      exact (hTc.mul ((NN_bump n).d_smooth.continuous.comp hqc).neg).aestronglyMeasurable
    · exact (integrable_indicator_iff hK.measurableSet).mpr (hTc.abs.continuousOn.integrableOn_compact hK)
    · refine fun n => Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ {z : V | qa 1 z ≤ 1}
      · rw [indicator_of_mem hz, (NN_deriv n _).deriv, neg_neg, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
      · have hz' : 1 < sq z := by rw [sq_qa]; exact not_le.mp hz
        rw [indicator_of_notMem hz, (NN_bump n).d_zero hz']; simp
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : sq z < 1
      · rw [indicator_of_mem (show z ∈ {z : V | sq z < 1} from hz)]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (1 - sq z)⁻¹
        filter_upwards [eventually_ge_atTop k] with n hn
        have h3 : 0 < 1 - sq z := by linarith
        have h4 : 1 ≤ (n:ℝ)*(1 - sq z) := by
          have : (1 - sq z)⁻¹ ≤ n := hk.le.trans (by exact_mod_cast hn)
          rwa [inv_le_iff_one_le_mul₀ h3] at this
        rw [(NN_deriv n _).deriv, neg_neg, Real.smoothTransition.one_of_one_le h4, mul_one]
      · rw [indicator_of_notMem (show z ∉ {z : V | sq z < 1} from hz)]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [(NN_deriv n _).deriv, neg_neg, Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith [not_lt.mp hz])), mul_zero]
  have h3 := ge_of_tendsto' h2 h1
  rw [integral_indicator hm'] at h3
  simpa only [add_zero] using h3

end OpenRange
