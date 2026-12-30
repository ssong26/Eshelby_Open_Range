import Step

/-! Lemma 5.1, part 1: the boundary layer of a Lipschitz domain has volume `O(h)`. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

/-- a layer of thickness `η` over a graph, inside a ball -/
theorem strip (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) (p : V) (ρ : ℝ) :
    ∃ C, 0 < C ∧ ∀ η, 0 < η → η ≤ 1 →
      volume.real {x : V | x ∈ Metric.ball p ρ ∧ g (e x).1 < (e x).2 ∧ (e x).2 ≤ g (e x).1 + η} ≤ C*η := by
  let v : V := e.symm (0, 1)
  have hev : ∀ t : ℝ, e (t • v) = (0, t) := fun t => by
    rw [map_smul]; simp [v]
  let U := Metric.ball p (ρ + 2*‖v‖)
  refine ⟨2*volume.real U + 1, by positivity, fun η hη hη1 => ?_⟩
  set S := {x : V | x ∈ Metric.ball p ρ ∧ g (e x).1 < (e x).2 ∧ (e x).2 ≤ g (e x).1 + η} with hSd
  have hSm : MeasurableSet S := by
    have c1 : Continuous fun x : V => g (e x).1 := by fun_prop
    have c2 : Continuous fun x : V => (e x).2 := by fun_prop
    exact Metric.isOpen_ball.measurableSet.inter ((isOpen_lt c1 c2).measurableSet.inter (isClosed_le c2 (c1.add continuous_const)).measurableSet)
  let N := ⌈η⁻¹⌉₊
  have hN1 : η⁻¹ ≤ N := Nat.le_ceil _
  have hN2 : (N:ℝ) < η⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNη : (N:ℝ)*η ≤ 2 := by
    have : (N:ℝ)*η ≤ (η⁻¹+1)*η := by gcongr
    rw [add_mul, inv_mul_cancel₀ hη.ne', one_mul] at this; linarith
  let D : ℕ → Set V := fun k => (fun x => x - ((k:ℝ)*η) • v) ⁻¹' S
  have hDm : ∀ k, MeasurableSet (D k) := fun k => (by fun_prop : Measurable fun x : V => x - ((k:ℝ)*η) • v) hSm
  have hDv : ∀ k, volume (D k) = volume S := fun k => by
    simp only [D, sub_eq_add_neg]; exact measure_preimage_add_right volume _ S
  have hval : ∀ k x, x ∈ D k → g (e x).1 + k*η < (e x).2 ∧ (e x).2 ≤ g (e x).1 + (k+1)*η := by
    intro k x hx
    have h1 : e (x - ((k:ℝ)*η) • v) = ((e x).1, (e x).2 - k*η) := by
      rw [map_sub, hev]; ext <;> simp
    have h2 := hx.2
    simp only [h1] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hdis : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hi hj => hij ?_
    obtain ⟨a1, a2⟩ := hval i x hi
    obtain ⟨b1, b2⟩ := hval j x hj
    have c1 : (i:ℝ)*η < (j+1)*η := by linarith
    have c2 : (j:ℝ)*η < (i+1)*η := by linarith
    have d1 : (i:ℝ) < j+1 := lt_of_mul_lt_mul_right c1 hη.le
    have d2 : (j:ℝ) < i+1 := lt_of_mul_lt_mul_right c2 hη.le
    have d1' : i < j+1 := by exact_mod_cast d1
    have d2' : j < i+1 := by exact_mod_cast d2
    omega
  have hsub : (⋃ k ∈ Finset.range N, D k) ⊆ U := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨k, hk, hx⟩ := hx
    have h1 : dist (x - ((k:ℝ)*η) • v) p < ρ := hx.1
    have hk' : (k:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
    rw [Metric.mem_ball]
    have h2 : dist x (x - ((k:ℝ)*η) • v) ≤ 2*‖v‖ := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr; exact (mul_le_mul_of_nonneg_right hk' hη.le).trans hNη
    linarith [dist_triangle x (x - ((k:ℝ)*η) • v) p]
  have hUf : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hSf : volume S ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun x hx => hx.1)
  have h1 := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdis (fun k _ => hDm k)] at h1
  simp only [hDv, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 : (N:ℝ)*volume.real S ≤ volume.real U := by
    have := ENNReal.toReal_mono hUf h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have h3 : η⁻¹*volume.real S ≤ volume.real U := (mul_le_mul_of_nonneg_right hN1 measureReal_nonneg).trans h2
  have h4 : volume.real S ≤ volume.real U*η := by
    rw [inv_mul_le_iff₀ hη] at h3; linarith
  have : 0 ≤ volume.real U := measureReal_nonneg
  nlinarith

theorem layer {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω) :
    ∃ C r0, 0 < C ∧ 0 < r0 ∧ ∀ h : V, ‖h‖ ≤ r0 → volume.real {x | x ∈ Ω ∧ x + h ∉ Ω} ≤ C*‖h‖ := by
  have hK : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- local statement
  have loc : ∀ p ∈ frontier Ω, ∃ ρ C r, 0 < ρ ∧ 0 < C ∧ 0 < r ∧ ∀ h : V, ‖h‖ ≤ r →
      volume.real {x | x ∈ Metric.ball p ρ ∧ x ∈ Ω ∧ x + h ∉ Ω} ≤ C*‖h‖ := by
    intro p hp
    obtain ⟨e, g, K, hg, hev⟩ := hL p hp
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨C, hC, hS⟩ := strip e hg.continuous p (ρ/2)
    let L := (K+1)*(‖(e : V →L[ℝ] (Fin 2 → ℝ) × ℝ)‖+1)
    have hLp : 0 < L := by positivity
    refine ⟨ρ/2, C*L, min (ρ/2) (1/L)/2, by positivity, by positivity, by positivity, fun h hh => ?_⟩
    have hh1 : ‖h‖ < ρ/2 := lt_of_le_of_lt hh (by
      have : 0 < min (ρ/2) (1/L) := by positivity
      linarith [min_le_left (ρ/2) (1/L)])
    have hh2 : L*‖h‖ ≤ 1 := by
      have h1 : ‖h‖ ≤ 1/L := hh.trans (by
        have : 0 < min (ρ/2) (1/L) := by positivity
        linarith [min_le_right (ρ/2) (1/L)])
      rw [le_div_iff₀ hLp] at h1; linarith
    rcases (norm_nonneg h).eq_or_lt with h0 | h0
    · have : h = 0 := norm_eq_zero.mp h0.symm
      have e0 : {x | x ∈ Metric.ball p (ρ/2) ∧ x ∈ Ω ∧ x + h ∉ Ω} = ∅ := by
        ext x; simp [this]
      rw [e0]; simp [this]
    have hη : 0 < L*‖h‖ := by positivity
    refine le_trans (ENNReal.toReal_mono ?_ (measure_mono ?_)) ((hS (L*‖h‖) hη hh2).trans (le_of_eq (by ring)))
    · exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun x hx => hx.1)
    · rintro x ⟨hx, hxΩ, hxh⟩
      have hx' : dist x p < ρ/2 := hx
      have a1 := (hball (y := x) (by linarith)).mp hxΩ
      have a2 : ¬ g (e (x+h)).1 < (e (x+h)).2 := fun hc => hxh ((hball (y := x+h) (by
        have := dist_triangle (x+h) x p
        rw [dist_eq_norm (x+h) x, add_sub_cancel_left] at this; linarith)).mpr hc)
      refine ⟨hx, a1, ?_⟩
      rw [map_add, Prod.fst_add, Prod.snd_add, not_lt] at a2
      have b0 : ‖e h‖ ≤ ‖(e : V →L[ℝ] (Fin 2 → ℝ) × ℝ)‖*‖h‖ := (e : V →L[ℝ] (Fin 2 → ℝ) × ℝ).le_opNorm h
      have b1 : ‖(e h).1‖ ≤ ‖e h‖ := norm_fst_le _
      have b2 : ‖(e h).2‖ ≤ ‖e h‖ := norm_snd_le _
      have b3 : |g ((e x).1 + (e h).1) - g (e x).1| ≤ K*‖(e h).1‖ := by
        have := hg.dist_le_mul ((e x).1 + (e h).1) (e x).1
        rwa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at this
      have b4 := (abs_le.mp b3).2
      have b5 := (abs_le.mp (by rwa [Real.norm_eq_abs] at b2 : |(e h).2| ≤ ‖e h‖)).1
      have b6 : (K:ℝ)*‖(e h).1‖ ≤ K*‖e h‖ := by gcongr
      have b7 : (K+1)*‖e h‖ ≤ L*‖h‖ := by
        calc _ ≤ ((K:ℝ)+1)*(‖(e : V →L[ℝ] (Fin 2 → ℝ) × ℝ)‖*‖h‖) := by gcongr
          _ ≤ ((K:ℝ)+1)*((‖(e : V →L[ℝ] (Fin 2 → ℝ) × ℝ)‖+1)*‖h‖) := by gcongr; linarith
          _ = _ := by simp only [L]; ring
      linarith
  choose! ρ C r hρ hC hr hloc using loc
  obtain ⟨t, htΩ, htc⟩ := hK.elim_nhds_subcover (fun p => Metric.ball p (ρ p/2)) fun p hp => Metric.ball_mem_nhds p (by have := hρ p hp; positivity)
  -- a uniform radius
  obtain ⟨r0, hr0, hr0t⟩ : ∃ r0 > 0, ∀ p ∈ t, r0 ≤ r p ∧ r0 < ρ p/2 := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, hq, hqm⟩ := t.exists_min_image (fun p => min (r p) (ρ p/2)) hne
      have h1 : 0 < min (r q) (ρ q/2) := lt_min (hr q (htΩ q hq)) (by have := hρ q (htΩ q hq); positivity)
      refine ⟨min (r q) (ρ q/2)/2, by positivity, fun p hp => ?_⟩
      have h2 := hqm p hp
      exact ⟨by linarith [min_le_left (r p) (ρ p/2)], by linarith [min_le_right (r p) (ρ p/2)]⟩
  refine ⟨∑ p ∈ t, C p + 1, r0, ?_, hr0, fun h hh => ?_⟩
  · have : 0 ≤ ∑ p ∈ t, C p := Finset.sum_nonneg fun p hp => (hC p (htΩ p hp)).le
    linarith
  have hcov : {x | x ∈ Ω ∧ x + h ∉ Ω} ⊆ ⋃ p ∈ t, {x | x ∈ Metric.ball p (ρ p) ∧ x ∈ Ω ∧ x + h ∉ Ω} := by
    rintro x ⟨hx, hxh⟩
    obtain ⟨x1, hx1s, hx1⟩ := hfr ho (convex_segment x (x+h)).isPreconnected ⟨x, left_mem_segment ℝ _ _, hx⟩
      ⟨x+h, right_mem_segment ℝ _ _, hxh⟩
    obtain ⟨p, hp, hx1p⟩ : ∃ p ∈ t, x1 ∈ Metric.ball p (ρ p/2) := by
      have := htc hx1; simp only [mem_iUnion] at this; obtain ⟨p, hp, h⟩ := this; exact ⟨p, hp, h⟩
    have hd : dist x x1 ≤ ‖h‖ := by
      obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx1s
      have : x - (α • x + β • (x + h)) = -(β • h) := by
        have : α = 1 - β := by linarith
        rw [this, sub_smul, one_smul, smul_add]; abel
      rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    simp only [mem_iUnion]
    refine ⟨p, hp, ?_, hx, hxh⟩
    rw [Metric.mem_ball] at hx1p ⊢
    linarith [dist_triangle x x1 p, (hr0t p hp).2]
  have hfin : ∀ p ∈ t, volume {x | x ∈ Metric.ball p (ρ p) ∧ x ∈ Ω ∧ x + h ∉ Ω} ≠ ⊤ := fun p _ =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun x hx => hx.1)
  calc volume.real {x | x ∈ Ω ∧ x + h ∉ Ω}
      ≤ volume.real (⋃ p ∈ t, {x | x ∈ Metric.ball p (ρ p) ∧ x ∈ Ω ∧ x + h ∉ Ω}) := by
        refine ENNReal.toReal_mono ?_ (measure_mono hcov)
        exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hfin) (measure_biUnion_finset_le _ _)
    _ ≤ ∑ p ∈ t, volume.real {x | x ∈ Metric.ball p (ρ p) ∧ x ∈ Ω ∧ x + h ∉ Ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ t, C p*‖h‖ := Finset.sum_le_sum fun p hp => hloc p (htΩ p hp) h (hh.trans (hr0t p hp).1)
    _ = (∑ p ∈ t, C p)*‖h‖ := by rw [Finset.sum_mul]
    _ ≤ _ := by gcongr; linarith

/-- growth of `Θ` away from a point of `Ω` -/
theorem theta_grow (δ0 : ℝ) : ∃ C, 0 < C ∧ ∀ c : ℝ, c < 0 → -1/(2*c) ≤ δ0 → ∀ (Ω : Set V), IsOpen Ω →
    Bornology.IsBounded Ω → volume Ω ≤ 2 → ∀ (A : Mat) (b : V) (e : ℝ), Aᵀ = A →
    (∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) → ∀ Am, (∀ i j, |A i j| ≤ Am) → ∀ z ∈ Ω, ∀ y : V, ‖y - z‖ ≤ 1 →
    |TT c (chi Ω) y + quad A b e y| ≤ C*(1+Am)*‖y - z‖^(7/4:ℝ) := by
  obtain ⟨C1, hC1, hH⟩ := grad_hold δ0
  refine ⟨3*(C1+6), by positivity, fun c hc hδ Ω ho hb hv A b e hA hK Am hAm z hz y hϱ1 => ?_⟩
  have hAm0 : 0 ≤ Am := (abs_nonneg _).trans (hAm 0 0)
  have hΩρ := chi_density ho.measurableSet hb
  rcases (norm_nonneg (y - z)).eq_or_lt with h0 | hϱ
  · have : y = z := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [this, hK z hz, abs_zero]; positivity
  set ϱ := ‖y - z‖ with hϱd
  let Th := fun x => TT c (chi Ω) x + quad A b e x
  let g : Fin 3 → V → ℝ := fun j w => conv (chi Ω) (Pole.grad c j) w / c + ((A *ᵥ w) j + (w ᵥ* A) j + b j)
  have hd : ∀ j w, HasDerivAt (fun t => Th (line j w t)) (g j w) 0 := fun j w =>
    ((GeminiEshelbyV4.hasDerivAt_conv_k hΩρ c j w).div_const c).add (quad_line A b e j w)
  have hg0 : ∀ j, g j z = 0 := by
    intro j
    refine (hd j z).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [line_mem ho hz j] with t ht using hK _ ht
  let K := (C1 + 6*Am)*ϱ^(3/4:ℝ)
  have hgK : ∀ j w, ‖w - z‖ ≤ ϱ → |g j w| ≤ K := by
    intro j w hw
    have h1 := hH c hc hδ Ω ho.measurableSet hb hv j w z
    have hvm : ∀ u : V, u ᵥ* A = A *ᵥ u := fun u => by rw [← mulVec_transpose, hA]
    have h2 : g j w = (conv (chi Ω) (Pole.grad c j) w / c - conv (chi Ω) (Pole.grad c j) z / c) + 2*(A *ᵥ (w - z)) j := by
      have := hg0 j
      simp only [g, hvm] at this ⊢
      rw [mulVec_sub, Pi.sub_apply]; linarith
    have h3 : |(A *ᵥ (w - z)) j| ≤ 3*(Am*ϱ) := by
      have : ∀ k, |A j k * (w - z) k| ≤ Am*ϱ := fun k => by
        rw [abs_mul]; exact mul_le_mul (hAm j k) ((norm_le_pi_norm (w - z) k).trans hw) (abs_nonneg _) hAm0
      simp only [mulVec, dotProduct, Fin.sum_univ_three]
      have c0 := abs_le.mp (this 0); have c1 := abs_le.mp (this 1); have c2 := abs_le.mp (this 2)
      rw [abs_le]; constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
    have h4 : ‖w - z‖^(3/4:ℝ) ≤ ϱ^(3/4:ℝ) := Real.rpow_le_rpow (norm_nonneg _) hw (by norm_num)
    have h5 : ϱ ≤ ϱ^(3/4:ℝ) := by
      calc ϱ = ϱ^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hϱ hϱ1 (by norm_num)
    rw [h2]
    calc _ ≤ |conv (chi Ω) (Pole.grad c j) w / c - conv (chi Ω) (Pole.grad c j) z / c| + |2*(A *ᵥ (w - z)) j| := abs_add_le _ _
      _ ≤ C1*ϱ^(3/4:ℝ) + 2*(3*(Am*ϱ^(3/4:ℝ))) := by
          rw [abs_mul, abs_two]
          refine add_le_add (h1.trans (by gcongr)) ?_
          have : 3*(Am*ϱ) ≤ 3*(Am*ϱ^(3/4:ℝ)) := by gcongr
          linarith
      _ = K := by simp only [K]; ring
  have hK0 : 0 ≤ K := by positivity
  let h : V := y - z
  have hh : ∀ j, |h j| ≤ ϱ := fun j => norm_le_pi_norm (y - z) j
  clear hϱd
  clear_value ϱ
  let w1 := line 0 z (h 0); let w2 := line 1 w1 (h 1); let w3 := line 2 w2 (h 2)
  have e3 : w3 = y := by
    ext j; simp only [w3, w2, w1, Pole.line, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> simp
  have nrm : ∀ w : V, (∀ j, |w j - z j| ≤ ϱ) → ‖w - z‖ ≤ ϱ := fun w hw =>
    (pi_norm_le_iff_of_nonneg hϱ.le).mpr fun j => hw j
  have s1 : |Th w1 - Th z| ≤ K*|h 0| := grow_line 0 (hd 0) fun t ht => hgK 0 _ (nrm _ fun j => by
    have := ht.trans (hh 0)
    fin_cases j <;> simp [Pole.line, hϱ.le, this])
  have s2 : |Th w2 - Th w1| ≤ K*|h 1| := grow_line 1 (hd 1) fun t ht => hgK 1 _ (nrm _ fun j => by
    have := ht.trans (hh 1); have := hh 0
    fin_cases j <;> simp [w1, Pole.line, hϱ.le, *])
  have s3 : |Th w3 - Th w2| ≤ K*|h 2| := grow_line 2 (hd 2) fun t ht => hgK 2 _ (nrm _ fun j => by
    have := ht.trans (hh 2); have := hh 0; have := hh 1
    fin_cases j <;> simp [w1, w2, Pole.line, *])
  have hz0' : Th z = 0 := hK z hz
  have hfin : |Th y| ≤ 3*(K*ϱ) := by
    have b1 : K*|h 0| ≤ K*ϱ := by gcongr; exact hh 0
    have b2 : K*|h 1| ≤ K*ϱ := by gcongr; exact hh 1
    have b3 : K*|h 2| ≤ K*ϱ := by gcongr; exact hh 2
    rw [← e3, abs_le]
    constructor
    · linarith [(abs_le.mp s1).1, (abs_le.mp s2).1, (abs_le.mp s3).1]
    · linarith [(abs_le.mp s1).2, (abs_le.mp s2).2, (abs_le.mp s3).2]
  have e4 : ϱ^(3/4:ℝ)*ϱ = ϱ^(7/4:ℝ) := by
    nth_rewrite 2 [← Real.rpow_one ϱ]; rw [← Real.rpow_add hϱ]; norm_num
  have h7 : 0 < ϱ^(7/4:ℝ) := by positivity
  have h8 : 3*(K*ϱ) = 3*(C1+6*Am)*ϱ^(7/4:ℝ) := by simp only [K]; rw [← e4]; ring
  rw [h8] at hfin
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ h7.le)
  nlinarith [mul_nonneg hC1.le hAm0]

end OpenRange
