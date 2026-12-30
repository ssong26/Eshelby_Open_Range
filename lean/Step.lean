import Fill

/-! Steps 1 and 2 of the proof of Theorem 1.2, for a normalised ellipsoid. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

/-- an ellipsoid of volume 1 with axes between `s` and `a` -/
structure Nrm (G B : Mat) (s a : ℝ) : Prop where
  pd : G.PosDef
  eq : G = B * Bᵀ
  det : |B.det| = 3/(4*Real.pi)
  sq0 : Real.sqrt G.det = 3/(4*Real.pi)
  spos : 0 < s
  s1 : s ≤ 1
  a1 : 1/2 ≤ a
  sa : 3/(4*Real.pi) ≤ s*a^2
  lo : ∀ v : V, s*R v ≤ R (Bᵀ *ᵥ v)
  hi : ∀ v : V, R (Bᵀ *ᵥ v) ≤ a*R v
  lo' : ∀ v : V, s*R v ≤ R (B *ᵥ v)
  hh : ∀ o, hs G o = R (Bᵀ *ᵥ o)
  gi : ∀ x : V, x ⬝ᵥ (G⁻¹ *ᵥ x) = (R (B⁻¹ *ᵥ x))^2

theorem R_zero : R (0:V) = 0 := by simp [Pole.R]

theorem conv_set {S : Set V} (hS : MeasurableSet S) (k : V → ℝ) (x : V) : conv (chi S) k x = ∫ y in S, k (x - y) := by
  rw [← chi_int hS]; unfold Pole.conv; congr 1; ext y; ring

theorem kap_set {δ : ℝ} {S : Set V} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) (x : V) :
    IntegrableOn (fun y => kap δ (x - y)) S := by
  have a := (Pole.absolute (chi_density hS hb) (kap_LI δ) x).integrableOn (s := S)
  refine (integrableOn_congr_fun (fun y hy => ?_) hS).mp a
  simp [chi, hy]

/-- `T` applied to a difference of sets -/
theorem TT_diff : ∃ C, 0 < C ∧ ∀ δ, 0 ≤ δ → ∀ (E Ω : Set V), MeasurableSet E → MeasurableSet Ω →
    Bornology.IsBounded E → Bornology.IsBounded Ω → ∀ ϱ, 0 < ϱ → volume (E \ Ω) ≤ ENNReal.ofReal (ϱ^3) →
    volume (Ω \ E) ≤ ENNReal.ofReal (ϱ^3) → ∀ x,
    |conv (chi E) (kap δ) x - conv (chi Ω) (kap δ) x| ≤ C*(1+δ)*ϱ^2 := by
  obtain ⟨C, hC, h⟩ := small_int
  refine ⟨C, hC, fun δ hδ E Ω hE hΩ bE bΩ ϱ hϱ h1 h2 x => ?_⟩
  have iE := kap_set (δ := δ) hE bE x
  have iΩ := kap_set (δ := δ) hΩ bΩ x
  have key : ∀ S : Set V, MeasurableSet S → Bornology.IsBounded S → volume S ≤ ENNReal.ofReal (ϱ^3) →
      0 ≤ ∫ y in S, kap δ (x - y) ∧ ∫ y in S, kap δ (x - y) ≤ C*(1+δ)*ϱ^2 := by
    intro S hS bS hv
    obtain ⟨i, b⟩ := h S hS ϱ hϱ hv x
    refine ⟨integral_nonneg fun y => (kap_bound hδ _).1, ?_⟩
    calc _ ≤ ∫ y in S, (1+δ)*(1/R (x - y)) :=
          setIntegral_mono (kap_set hS bS x) (i.const_mul _) fun y => (kap_bound hδ _).2
      _ = (1+δ)*∫ y in S, 1/R (x - y) := integral_const_mul _ _
      _ ≤ (1+δ)*(C*ϱ^2) := by gcongr
      _ = _ := by ring
  rw [conv_set hE, conv_set hΩ, ← integral_inter_add_sdiff hΩ iE, ← integral_inter_add_sdiff hE iΩ, inter_comm Ω E]
  have a := key _ (hE.diff hΩ) (bE.subset sdiff_subset) h1
  have b := key _ (hΩ.diff hE) (bΩ.subset sdiff_subset) h2
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Step 2: the two quadratic polynomials are close. -/
theorem step2 (δ0 : ℝ) : ∃ C, 0 < C ∧ ∀ c : ℝ, c < 0 → -1/(2*c) ≤ δ0 → ∀ (Ω : Set V), IsOpen Ω →
    Bornology.IsBounded Ω → ∀ (A : Mat) (b : V) (e : ℝ), Aᵀ = A →
    (∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) → ∀ (G B : Mat) (s a : ℝ), Nrm G B s a →
    ∀ ϱ, 0 < ϱ → ϱ^3 ≤ 1/1000 → volume (EG G \ Ω) ≤ ENNReal.ofReal (ϱ^3) →
    volume (Ω \ EG G) ≤ ENNReal.ofReal (ϱ^3) →
    (∀ i j, |(Bᵀ * (A - PP (-1/(2*c)) G) * B) i j| ≤ C*ϱ^2) ∧ (∀ i, |(Bᵀ *ᵥ b) i| ≤ C*ϱ^2) ∧
      |e + tau (-1/(2*c)) G| ≤ C*ϱ^2 := by
  obtain ⟨C, hC, hT⟩ := TT_diff
  refine ⟨1000*(C*(1+|δ0|)), by positivity, fun c hc hδ Ω ho hb A b e hA hK G B s a hN ϱ hϱ hϱ1 h1 h2 => ?_⟩
  have hp := Real.pi_pos
  have hd0 : 0 ≤ -1/(2*c) := div_nonneg_of_nonpos (by norm_num) (by linarith)
  have hd1 : -1/(2*c) ≤ |δ0| := hδ.trans (le_abs_self _)
  have hTT := TT_kap hc.ne (chi Ω)
  generalize -1/(2*c) = δ at *
  let P := PP δ G
  let M := Bᵀ * (A - P) * B
  have hPs : Pᵀ = P := by
    ext i j; rw [transpose_apply]; simp only [P, PP, of_apply]; congr 2; ext o; ring
  have hM : Mᵀ = M := by
    simp only [M, transpose_mul, transpose_transpose, transpose_sub, hA, hPs, Matrix.mul_assoc]
  have hB : B.det ≠ 0 := by
    intro h; have := hN.det; rw [h, abs_zero] at this
    have : 0 < 3/(4*Real.pi) := by positivity
    linarith
  have hE : EG G = EB B := EG_eq hN.gi
  let S : Set V := {v | B *ᵥ v ∈ Ω}
  have hS : volume ({v : V | R v < 1} \ S) ≤ ENNReal.ofReal (1/200) := by
    have e1 : {v : V | R v < 1} \ S = (fun v => B *ᵥ v) ⁻¹' (EG G \ Ω) := by
      ext v
      change (R v < 1 ∧ ¬ B *ᵥ v ∈ Ω) ↔ (B *ᵥ v ∈ EG G ∧ ¬ B *ᵥ v ∈ Ω)
      rw [hE, EB_mem hB]
    have hEm : MeasurableSet (EG G \ Ω) := (EG_open G).measurableSet.diff ho.measurableSet
    have e2 := Real.map_matrix_volume_pi_eq_smul_volume_pi hB
    have hBm : Measurable (Matrix.toLin' B) := (LinearMap.continuous_of_finiteDimensional _).measurable
    have e3 : volume ((fun v => B *ᵥ v) ⁻¹' (EG G \ Ω)) = ENNReal.ofReal |B.det⁻¹| * volume (EG G \ Ω) := by
      have := congrArg (fun μ => μ (EG G \ Ω)) e2
      simp only [Measure.smul_apply, smul_eq_mul] at this
      rw [Measure.map_apply hBm hEm] at this
      rw [← this]; congr 1
    rw [e1, e3]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_inv, hN.det, inv_div]
    have := Real.pi_lt_d2
    calc 4*Real.pi/3*ϱ^3 ≤ 4*Real.pi/3*(1/1000) := by gcongr
      _ ≤ 1/200 := by linarith
  have hsm := quad_small hM (β := Bᵀ *ᵥ b) (p0 := e + tau δ G) (ε := C*(1+|δ0|)*ϱ^2) hS (fun v hv hv1 => by
    have hx : B *ᵥ v ∈ Ω := hv
    have hxE : B *ᵥ v ∈ EG G := by rw [hE, EB_mem hB]; exact hv1
    have a1 := hK _ hx
    rw [hTT] at a1
    have a2 := EG_in hd0 hN.pd (x := B *ᵥ v) (le_of_lt hxE)
    have a3 := hT δ hd0 (EG G) Ω (EG_open G).measurableSet ho.measurableSet (EG_bdd hN.pd) hb ϱ hϱ h1 h2 (B *ᵥ v)
    have a4 : quad M (Bᵀ *ᵥ b) (e + tau δ G) v =
        conv (chi (EG G)) (kap δ) (B *ᵥ v) - conv (chi Ω) (kap δ) (B *ᵥ v) := by
      have : conv (chi Ω) (kap δ) (B *ᵥ v) = -quad A b e (B *ᵥ v) := by linarith
      rw [a2, this]
      unfold quad
      have b1 : v ⬝ᵥ (M *ᵥ v) = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v)) - (B *ᵥ v) ⬝ᵥ (P *ᵥ (B *ᵥ v)) := by
        simp only [M]
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, dotProduct_sub]
      have b2 : (Bᵀ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ (B *ᵥ v) := by rw [dotProduct_mulVec, ← mulVec_transpose]
      rw [b1, b2]; ring
    rw [a4]
    refine a3.trans ?_
    gcongr)
  have hQ : 0 ≤ C*(1+|δ0|)*ϱ^2 := by positivity
  refine ⟨fun i j => (hsm.1 i j).trans ?_, fun i => (hsm.2.1 i).trans ?_, hsm.2.2.trans ?_⟩ <;> linarith

/-! ### Step 1 -/
theorem line_lin (j : Fin 3) (x : V) (t u : ℝ) : line j (line j x t) u = line j x (t + u) := by
  unfold Pole.line; rw [add_smul, add_assoc]

theorem grow_line {f : V → ℝ} {g : V → ℝ} (j : Fin 3) (hd : ∀ x, HasDerivAt (fun t => f (line j x t)) (g x) 0)
    {x : V} {h K : ℝ} (hK : ∀ t, |t| ≤ |h| → |g (line j x t)| ≤ K) : |f (line j x h) - f x| ≤ K*|h| := by
  have hd' : ∀ t, HasDerivAt (fun t => f (line j x t)) (g (line j x t)) t := by
    intro t
    have h1 := hd (line j x t)
    simp only [line_lin] at h1
    have h2 : HasDerivAt (fun s => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h3 : HasDerivAt (fun u => f (line j x (t + u))) (g (line j x t)) (t - t) := by rwa [sub_self]
    have h4 := HasDerivAt.comp (h₂ := fun u => f (line j x (t + u))) (h := fun s => s - t) t h3 h2
    rw [mul_one] at h4
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [Function.comp_def]
  have h5 := (convex_uIcc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => f (line j x t))
    (f' := fun t => g (line j x t)) (C := K) (fun t _ => (hd' t).hasDerivWithinAt) (fun t ht => hK t (by
      have := abs_sub_left_of_mem_uIcc ht; simpa using this)) left_mem_uIcc right_mem_uIcc
  simpa [Pole.line] using h5

theorem step1 (δ0 : ℝ) : ∃ C, 0 < C ∧ ∀ c : ℝ, c < 0 → -1/(2*c) ≤ δ0 → ∀ (Ω : Set V), IsOpen Ω →
    Bornology.IsBounded Ω → LipDom Ω → Ω.Nonempty → volume Ω ≤ 2 → ∀ (p : V) (d : ℝ),
    (∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d) → ∀ (A : Mat) (b : V) (e : ℝ), Aᵀ = A →
    (∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) → ∀ Am, (∀ i j, |A i j| ≤ Am) → ∀ (E : Set V) ϱ, 0 < ϱ → ϱ ≤ 1 →
    volume (E \ Ω) ≤ ENNReal.ofReal (ϱ^3) → ∀ (x : V) ρ, 4*ϱ ≤ ρ → C*(1+Am)*ϱ^(7/4:ℝ) < ρ^2 →
    {y : V | R (y - x) < ρ} ⊆ E → x ∈ Ω := by
  obtain ⟨C1, hC1, hH⟩ := grad_hold δ0
  refine ⟨128*3*(C1+6), by positivity, fun c hc hδ Ω ho hb hL hn hv p d hF A b e hA hK Am hAm E ϱ hϱ hϱ1 hE x ρ hρ hρ2 hsub => ?_⟩
  by_contra hx
  have hAm0 : 0 ≤ Am := (abs_nonneg _).trans (hAm 0 0)
  have hΩρ := chi_density ho.measurableSet hb
  have meet : ∀ y, R (y - x) ≤ ρ - ϱ → ∃ z ∈ Ω, R (z - y) < ϱ := by
    intro y hy
    by_contra hh
    push Not at hh
    have h1 : {z : V | R (z - y) < ϱ} ⊆ E \ Ω := by
      intro z hz
      have hz' : R (z - y) < ϱ := hz
      refine ⟨hsub ?_, fun h => absurd hz' (not_lt.mpr (hh z h))⟩
      have := R_tri (z - y) (y - x)
      rw [sub_add_sub_cancel] at this
      change R (z - x) < ρ; linarith
    have h2 := (measure_mono h1).trans hE
    rw [ball_vol hϱ, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have := Real.pi_gt_three
    have : 0 < ϱ^3 := by positivity
    nlinarith
  obtain ⟨z0, hz0, hz0d⟩ := meet x (by rw [sub_self, R_zero]; linarith)
  obtain ⟨x1, hx1s, hx1⟩ := hfr ho (convex_segment z0 x).isPreconnected ⟨z0, left_mem_segment ℝ z0 x, hz0⟩
    ⟨x, right_mem_segment ℝ z0 x, hx⟩
  have hx1d : R (x1 - x) ≤ ϱ := by
    obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx1s
    have : α • z0 + β • x - x = α • (z0 - x) := by
      rw [smul_sub]; have : β = 1 - α := by linarith
      rw [this, sub_smul, one_smul]; abel
    rw [this]
    rcases hα.eq_or_lt with h | h
    · rw [← h, zero_smul, R_zero]; exact hϱ.le
    · rw [R_smul _ _ h]
      have := R_nonneg (z0 - x)
      nlinarith
  obtain ⟨y, hy1, hy2⟩ := nondeg ho hb hL hn hc hF hK hx1 (r := ρ/4) (by linarith)
  have hyR : R (y - x1) ≤ ρ/2 := by
    rw [sq_eq] at hy1
    have := abs_le_of_sq_le_sq' hy1 (by linarith) |>.2
    linarith
  obtain ⟨z, hz, hzd⟩ := meet y (by
    have := R_tri (y - x1) (x1 - x); rw [sub_add_sub_cancel] at this; linarith)
  -- the gradient at z vanishes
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
  have hh : ∀ j, |h j| ≤ ϱ := fun j => by
    have h1 := coord_le_R (z - y) j
    simp only [h, Pi.sub_apply] at h1 ⊢
    rw [abs_sub_comm]; linarith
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
  have hfin : Th y ≤ 3*(K*ϱ) := by
    have b1 : K*|h 0| ≤ K*ϱ := by gcongr; exact hh 0
    have b2 : K*|h 1| ≤ K*ϱ := by gcongr; exact hh 1
    have b3 : K*|h 2| ≤ K*ϱ := by gcongr; exact hh 2
    rw [← e3]
    linarith [(abs_le.mp s1).2, (abs_le.mp s2).2, (abs_le.mp s3).2]
  have hy2' : (ρ/4)^2/8 ≤ Th y := hy2
  have e4 : ϱ^(3/4:ℝ)*ϱ = ϱ^(7/4:ℝ) := by
    nth_rewrite 2 [← Real.rpow_one ϱ]; rw [← Real.rpow_add hϱ]; norm_num
  have h7 : 0 < ϱ^(7/4:ℝ) := by positivity
  have h8 : 3*(K*ϱ) = 3*(C1+6*Am)*ϱ^(7/4:ℝ) := by simp only [K]; rw [← e4]; ring
  rw [h8] at hfin
  have h9 : (C1 + 6*Am)*ϱ^(7/4:ℝ) ≤ (C1+6)*(1+Am)*ϱ^(7/4:ℝ) := by
    apply mul_le_mul_of_nonneg_right _ h7.le
    nlinarith [mul_nonneg hC1.le hAm0]
  nlinarith

end OpenRange
