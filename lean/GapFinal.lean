import Shape

/-! Proposition 3.1 and Theorem 1.1 of the open-range paper. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal
noncomputable section
namespace OpenRange
open Pole (R)
open JohnV4 (Certificate FieldData shift openQuad closedQuad)
attribute [local instance] Certificate.fi Certificate.ne

theorem r2_eq (q y : V) : V4.r2 q y = (R (q-y))^2 := by
  rw [R_sq]; rfl

theorem kernel_eq (H : M) (c : ℝ) (q y : V) : V4.kernel H c q y =
    1/(8*Real.pi) * (supp H q (q-y) / (R (q-y))^3 * (1 - 2*c - 3*((q-y) 2^2/(R (q-y))^2))) := by
  unfold V4.kernel V4.radial V4.axial
  rw [r2_eq, Real.sqrt_sq (R_nonneg _)]
  unfold supp
  have := Real.pi_pos
  simp only [Pi.sub_apply]
  rw [div_mul_eq_div_div]
  ring

/-- Proposition 3.1. `S` and `A` are the squares of the smallest and largest semi-axes. -/
theorem prop {Ω : Set V} (ho : IsOpen Ω) (D : Certificate Ω) {c : ℝ} (hF : FieldData D c)
    (h1 : -1 < c) (h2 : c < 1/2) (X : Axes D.G D.H) {S A : ℝ} (hS0 : 0 < S)
    (hS : ∀ j, S ≤ X.l j) (hA : ∀ j, X.l j ≤ A) :
    volume.real (openQuad D.c D.H \ Ω) ≤ 8*Real.pi/3 * (2/3*(1+c)) *
        (Real.sqrt (72*(2/3*(1+c))*(2*Real.sqrt A)^5/(Real.sqrt S*(D.G 0 0 + D.G 1 1))))^3 ∧
    volume.real (openQuad D.c D.H \ Ω) ≤
        4*Real.sqrt 2*Real.pi/3 * Real.sqrt (2/3*(1/2-c)) *
        (Real.sqrt (72*(2/3*(1/2-c))*(2*Real.sqrt A)^5/(Real.sqrt S*D.G 2 2)))^3 := by
  have hA0 : 0 < A := (X.pos 0).trans_le (hA 0)
  have hpi := Real.pi_pos
  let U := V4.ell D.H \ shift Ω D.c
  have hUm : MeasurableSet U := (V4.openEll D.H).measurableSet.diff
    (ho.preimage (continuous_id.add continuous_const)).measurableSet
  have hUf : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono sdiff_subset)
    rw [ell_vol D.pd]; exact ENNReal.ofReal_ne_top
  have hUE : ∀ y ∈ U, Q D.H y < 1 := fun y hy => hy.1
  have hvol : volume.real (openQuad D.c D.H \ Ω) = volume.real U := by
    unfold Measure.real
    rw [← measure_preimage_add_right volume D.c]
    congr 2
    ext x
    simp [openQuad, shift, V4.ell, U]
  have hsH : ∀ z, (Real.sqrt S)^2 * Q D.H z ≤ (R z)^2 := by
    intro z; rw [Real.sq_sqrt hS0.le]; exact X.small hS z
  have hlen : ∀ i, ∀ y ∈ U, R (D.p i - y) ≤ 2*Real.sqrt A := by
    intro i y hy
    have a := Q_le_supp D.pd (D.contact i) (hUE y hy)
    have b := supp_sq D.pd (z := D.p i - y) (D.contact i)
    have e := Q_nonneg D.pd (D.p i - y)
    have q4 : Q D.H (D.p i - y) ≤ 4 := by nlinarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hA0.le]
    have := X.large hA (D.p i - y)
    nlinarith
  have hG : ∀ j, 0 < D.G j j := fun j => hS0.trans_le (X.le_diag hS j)
  have hm (j) (y) (hy : y ∈ U) := moment D.pd D.inverse D.positive D.total D.contact D.first
    D.second y (hUE y hy) j (hG j)
  obtain ⟨hint, hz⟩ := identity D hF
  have hRc : ∀ z : V, z 2^2 ≤ (R z)^2 := fun z => by
    rw [R_sq]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hR := R_meas
  let φ : V → ℝ := fun z => 1 - (z 2)^2/(R z)^2
  let ψ : V → ℝ := fun z => (z 2)^2/(R z)^2
  have hψs : ∀ r : ℝ, 0 < r → ∀ z, ψ (r • z) = ψ z := by
    intro r hr z
    simp only [ψ, R_smul z r hr, Pi.smul_apply, smul_eq_mul, mul_pow]
    exact mul_div_mul_left _ _ (by positivity)
  have hψn : ∀ z, ψ (-z) = ψ z := by intro z; simp [ψ, R_neg]
  have hψR : ∀ z, ψ z * (R z)^2 = (z 2)^2 := by
    intro z
    rcases (sq_nonneg (R z)).eq_or_lt with h | h
    · have := hRc z
      rw [← h] at this ⊢
      nlinarith [sq_nonneg (z 2)]
    · exact div_mul_cancel₀ _ h.ne'
  constructor
  · rw [hvol]
    have hδ : 0 < 2/3*(1+c) := by linarith
    have he (i) : (fun y => supp D.H (D.p i) (D.p i - y) / (R (D.p i - y))^3 *
        (φ (D.p i - y) - 2/3*(1+c))) =
        fun y => (8*Real.pi/3) * V4.kernel D.H c (D.p i) y := by
      funext y; rw [kernel_eq]; simp only [φ]; field_simp; ring
    have h := core D.pd D.positive D.total D.contact hUm hUf hUE φ (by fun_prop)
      (fun z => by
        simp only [φ, sub_nonneg]
        exact div_le_one_of_le₀ (hRc z) (sq_nonneg _))
      (fun r hr z => by change 1 - ψ _ = 1 - ψ _; rw [hψs r hr])
      (fun z => by change 1 - ψ _ = 1 - ψ _; rw [hψn])
      (θ := 2/3*(1+c)) (s := Real.sqrt S) (l := 2*Real.sqrt A)
      (m := (D.G 0 0 + D.G 1 1)/18) (κ := 4*Real.pi/3*(2/3*(1+c)))
      hδ (Real.sqrt_pos.mpr hS0) (by positivity) (by have := hG 0; have := hG 1; positivity)
      (by positivity) hsH hlen
      (by
        intro y hy
        have a := hm 0 y hy
        have b := hm 1 y hy
        have e : ∀ i, D.w i * (supp D.H (D.p i) (D.p i - y) *
            (φ (D.p i - y) * (R (D.p i - y))^2)) =
            D.w i * (supp D.H (D.p i) (D.p i - y) * ((D.p i - y) 0)^2) +
            D.w i * (supp D.H (D.p i) (D.p i - y) * ((D.p i - y) 1)^2) := by
          intro i
          have : φ (D.p i - y) * (R (D.p i - y))^2 =
              ((D.p i - y) 0)^2 + ((D.p i - y) 1)^2 := by
            change (1 - ψ _) * _ = _
            rw [sub_mul, hψR, R_sq]; ring
          rw [this]; ring
        simp only [e, Finset.sum_add_distrib]
        linarith)
      (cap _ hδ)
      (fun i => by rw [he]; exact (hint i).const_mul _)
      (by
        simp only [he, integral_const_mul]
        calc _ = 8*Real.pi/3 * ∑ i, D.w i * ∫ y in U, V4.kernel D.H c (D.p i) y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hz, mul_zero])
    refine h.trans (le_of_eq ?_)
    rw [show 4*(2/3*(1+c))*(2*Real.sqrt A)^5/(Real.sqrt S*((D.G 0 0 + D.G 1 1)/18)) =
      72*(2/3*(1+c))*(2*Real.sqrt A)^5/(Real.sqrt S*(D.G 0 0 + D.G 1 1)) by
        have := hG 0; have := hG 1; have := Real.sqrt_pos.mpr hS0
        field_simp; ring]
    ring
  · rw [hvol]
    have hδ : 0 < 2/3*(1/2-c) := by linarith
    have he (i) : (fun y => supp D.H (D.p i) (D.p i - y) / (R (D.p i - y))^3 *
        (ψ (D.p i - y) - 2/3*(1/2-c))) =
        fun y => (-(8*Real.pi/3)) * V4.kernel D.H c (D.p i) y := by
      funext y; rw [kernel_eq]; simp only [ψ]; field_simp; ring
    have h := core D.pd D.positive D.total D.contact hUm hUf hUE ψ (by fun_prop)
      (fun z => by positivity) hψs hψn
      (θ := 2/3*(1/2-c)) (s := Real.sqrt S) (l := 2*Real.sqrt A)
      (m := D.G 2 2/18) (κ := 2*Real.pi/3*Real.sqrt (2*(2/3*(1/2-c))))
      hδ (Real.sqrt_pos.mpr hS0) (by positivity) (by have := hG 2; positivity)
      (by positivity) hsH hlen
      (by
        intro y hy
        simp only [hψR]
        exact hm 2 y hy)
      (band' _ hδ)
      (fun i => by rw [he]; exact (hint i).const_mul _)
      (by
        simp only [he, integral_const_mul]
        calc _ = -(8*Real.pi/3) * ∑ i, D.w i * ∫ y in U, V4.kernel D.H c (D.p i) y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hz, mul_zero])
    refine h.trans (le_of_eq ?_)
    rw [show 4*(2/3*(1/2-c))*(2*Real.sqrt A)^5/(Real.sqrt S*(D.G 2 2/18)) =
      72*(2/3*(1/2-c))*(2*Real.sqrt A)^5/(Real.sqrt S*D.G 2 2) by
        have := hG 2; have := Real.sqrt_pos.mpr hS0
        field_simp; ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring

/-- `Λ = diam Ω / |Ω|^{1/3}`, with the Euclidean diameter. -/
def Lam (Ω : Set V) : ℝ := eDiam Ω / (volume.real Ω)^(1/3 : ℝ)

theorem half_pow {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x)^3 = x^(3/2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

set_option maxHeartbeats 2000000 in
/-- Theorem 1.1 for one certificate. -/
theorem gapD {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (D : Certificate Ω) {c : ℝ} (hF : FieldData D c) (h1 : -1 < c) (h2 : c < 1/2) :
    volume.real (openQuad D.c D.H \ Ω) / volume.real Ω ≤
      8*Real.pi/3*(648*Real.pi^2)^(3/2 : ℝ) * Lam Ω^12 * (2/3*(1+c))^(5/2 : ℝ) ∧
    volume.real (openQuad D.c D.H \ Ω) / volume.real Ω ≤
      4*Real.sqrt 2*Real.pi/3*(648*Real.sqrt 3*Real.pi^3)^(3/2 : ℝ) *
        Lam Ω^(33/2 : ℝ) * (2/3*(1/2-c))^2 := by
  obtain ⟨X⟩ := axes D.gpd D.inverse
  have hpi := Real.pi_pos
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ X.l Finset.univ_nonempty
  obtain ⟨b, -, hbm⟩ := Finset.exists_min_image Finset.univ X.l Finset.univ_nonempty
  have hA : ∀ j, X.l j ≤ X.l a := fun j => ha j (Finset.mem_univ _)
  have hS : ∀ j, X.l b ≤ X.l j := fun j => hbm j (Finset.mem_univ _)
  obtain ⟨p1, p2⟩ := prop ho D hF h1 h2 X (X.pos b) hS hA
  set A := X.l a with hAd
  set S := X.l b with hSd
  have hA0 : 0 < A := X.pos a
  have hS0 : 0 < S := X.pos b
  set d := eDiam Ω with hd
  set v := volume.real Ω with hv
  have hvf : volume Ω ≠ ⊤ := WholeV4.finiteVol hb
  have hv0 : 0 < v := ENNReal.toReal_pos (ho.measure_pos volume hne).ne' hvf
  have hd0 : 0 ≤ d := Metric.diam_nonneg
  have hdA : 4/3*A ≤ d^2 := spread hb D X a
  have hdpos : 0 < d := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h] at hdA; nlinarith
    · exact h
  let P := X.l 0 * X.l 1 * X.l 2
  have hP0 : 0 < P := mul_pos (mul_pos (X.pos 0) (X.pos 1)) (X.pos 2)
  have hvP : v ≤ 4*Real.pi/3*Real.sqrt P := by
    have hs : volume Ω ≤ volume (V4.ell D.H) := by
      rw [← measure_preimage_add_right volume D.c Ω]
      exact measure_mono fun x hx => D.inside x hx
    rw [ell_vol D.pd] at hs
    have hdet : (D.H.det)⁻¹ = P := by
      have : D.H.det * D.G.det = 1 := by rw [← det_mul, D.inverse, det_one]
      rw [eq_inv_of_mul_eq_one_left this, inv_inv, X.det_eq, Fin.prod_univ_three]
    rw [hdet] at hs
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hs
  have hsA := Real.sqrt_pos.mpr hA0
  have hsS := Real.sqrt_pos.mpr hS0
  have hAA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0.le
  have hSS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h3 := Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  -- the longest axis
  have hl : 2*Real.sqrt A ≤ Real.sqrt 3*d := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  -- the shortest axis
  have hPS : Real.sqrt P ≤ A*Real.sqrt S := by
    rw [show A*Real.sqrt S = Real.sqrt (A^2*S) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA0.le]]
    apply Real.sqrt_le_sqrt
    have q0 := X.pos 0; have q1 := X.pos 1; have q2 := X.pos 2
    have a0 := hA 0; have a1 := hA 1; have a2 := hA 2
    have key : ∀ x y z : ℝ, 0 < x → 0 < y → x ≤ A → y ≤ A → z = S → x*y*z ≤ A^2*S := by
      intro x y z hx hy hxA hyA hz
      rw [hz, sq]; gcongr
    have : S = X.l 0 ∨ S = X.l 1 ∨ S = X.l 2 := by
      rw [hSd]; fin_cases b <;> simp
    rcases this with h | h | h
    · have := key _ _ _ q1 q2 a1 a2 h.symm; simp only [P]; linarith
    · have := key _ _ _ q0 q2 a0 a2 h.symm; simp only [P]; linarith
    · exact key _ _ _ q0 q1 a0 a1 h.symm
  have hs : v/(Real.pi*d^2) ≤ Real.sqrt S := by
    rw [div_le_iff₀ (by positivity)]
    calc v ≤ 4*Real.pi/3*(A*Real.sqrt S) := hvP.trans (by gcongr)
      _ = Real.pi*Real.sqrt S*(4/3*A) := by ring
      _ ≤ Real.pi*Real.sqrt S*d^2 := by gcongr
      _ = _ := by ring
  -- the horizontal trace
  have hg0 : 0 < D.G 0 0 + D.G 1 1 := by
    have := X.le_diag hS 0; have := X.le_diag hS 1; linarith
  have hg : Real.sqrt 3*v/(Real.pi*d) ≤ D.G 0 0 + D.G 1 1 := by
    have t := X.trace_eq
    rw [Fin.sum_univ_three] at t
    have t2 := X.diag_le hA 2
    have hsq : 4*P ≤ A*(D.G 0 0 + D.G 1 1)^2 := by
      have q0 := X.pos 0; have q1 := X.pos 1; have q2 := X.pos 2
      have key : ∀ x y z : ℝ, 0 < x → 0 < y → z = A → x + y ≤ D.G 0 0 + D.G 1 1 →
          4*(x*y*z) ≤ A*(D.G 0 0 + D.G 1 1)^2 := by
        intro x y z hx hy hz hxy
        have : 4*(x*y) ≤ (D.G 0 0 + D.G 1 1)^2 := by
          have : (x+y)^2 ≤ (D.G 0 0 + D.G 1 1)^2 := by gcongr
          nlinarith [sq_nonneg (x-y)]
        rw [hz]; nlinarith
      have : A = X.l 0 ∨ A = X.l 1 ∨ A = X.l 2 := by
        rw [hAd]; fin_cases a <;> simp
      rcases this with h | h | h
      · have := key _ _ _ q1 q2 h.symm (by linarith); simp only [P]; linarith
      · have := key _ _ _ q0 q2 h.symm (by linarith); simp only [P]; linarith
      · exact key _ _ _ q0 q1 h.symm (by linarith)
    have h5 : 2*Real.sqrt P ≤ Real.sqrt A*(D.G 0 0 + D.G 1 1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le, Real.sq_sqrt hA0.le]
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h6 : 3*v ≤ Real.sqrt 3*((D.G 0 0 + D.G 1 1)*(Real.pi*d)) := by
      calc 3*v ≤ 2*Real.pi*(2*Real.sqrt P) := by linarith
        _ ≤ 2*Real.pi*(Real.sqrt A*(D.G 0 0 + D.G 1 1)) := by gcongr
        _ = Real.pi*(D.G 0 0 + D.G 1 1)*(2*Real.sqrt A) := by ring
        _ ≤ Real.pi*(D.G 0 0 + D.G 1 1)*(Real.sqrt 3*d) := by gcongr
        _ = _ := by ring
    have h7 : Real.sqrt 3*(Real.sqrt 3*v) ≤ Real.sqrt 3*((D.G 0 0 + D.G 1 1)*(Real.pi*d)) := by
      rw [← mul_assoc, h33]; exact h6
    exact le_of_mul_le_mul_left h7 h3
  have hg3 : (v/(Real.pi*d^2))^2 ≤ D.G 2 2 := by
    calc _ ≤ (Real.sqrt S)^2 := by gcongr
      _ = S := Real.sq_sqrt hS0.le
      _ ≤ _ := X.le_diag hS 2
  have h35 : (Real.sqrt 3)^5 = 9*Real.sqrt 3 := by
    calc _ = (Real.sqrt 3*Real.sqrt 3)^2*Real.sqrt 3 := by ring
      _ = _ := by rw [h33]; norm_num
  let Λ := Lam Ω
  have hv3 : 0 < v^(1/3 : ℝ) := by positivity
  have hv3' : (v^(1/3 : ℝ))^3 = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
  have hΛ0 : 0 < Λ := by simp only [Λ, Lam]; positivity
  have hdΛ : d = Λ*v^(1/3 : ℝ) := (div_mul_cancel₀ d hv3.ne').symm
  set u := v^(1/3 : ℝ) with hu
  constructor
  · have hδ : 0 < 2/3*(1+c) := by linarith
    set δ := 2/3*(1+c)
    rw [div_le_iff₀ hv0]
    have hin : 72*δ*(2*Real.sqrt A)^5/(Real.sqrt S*(D.G 0 0 + D.G 1 1)) ≤
        648*Real.pi^2*(Λ^8*u^2)*δ := by
      calc _ ≤ 72*δ*(Real.sqrt 3*d)^5/((v/(Real.pi*d^2))*(Real.sqrt 3*v/(Real.pi*d))) := by gcongr
        _ = 648*Real.pi^2*(d^8/v^2)*δ := by
            rw [mul_pow, h35]; field_simp; norm_num
        _ = _ := by rw [← hv3', hdΛ]; field_simp
    refine p1.trans ?_
    calc _ ≤ 8*Real.pi/3*δ*(Real.sqrt (648*Real.pi^2*(Λ^8*u^2)*δ))^3 := by gcongr
      _ = _ := by
        have e1 : (Λ^8*u^2)^(3/2 : ℝ) = Λ^12*v := by
          rw [← half_pow (by positivity), show Λ^8*u^2 = (Λ^4*u)^2 by ring,
            Real.sqrt_sq (by positivity), mul_pow, hv3']; ring
        have e2 : δ^(5/2 : ℝ) = δ*δ^(3/2 : ℝ) := by
          rw [show (5/2 : ℝ) = 1 + 3/2 by norm_num, Real.rpow_add hδ, Real.rpow_one]
        rw [half_pow (by positivity), Real.mul_rpow (by positivity) hδ.le,
          Real.mul_rpow (by positivity) (by positivity), e1, e2]
        ring
  · have hδ : 0 < 2/3*(1/2-c) := by linarith
    set δ := 2/3*(1/2-c)
    rw [div_le_iff₀ hv0]
    have hin : 72*δ*(2*Real.sqrt A)^5/(Real.sqrt S*D.G 2 2) ≤
        648*Real.sqrt 3*Real.pi^3*(Λ^11*u^2)*δ := by
      calc _ ≤ 72*δ*(Real.sqrt 3*d)^5/((v/(Real.pi*d^2))*(v/(Real.pi*d^2))^2) := by gcongr
        _ = 648*Real.sqrt 3*Real.pi^3*(d^11/v^3)*δ := by
            rw [mul_pow, h35]; field_simp; norm_num
        _ = _ := by rw [← hv3', hdΛ]; field_simp
    refine p2.trans ?_
    calc _ ≤ 4*Real.sqrt 2*Real.pi/3*Real.sqrt δ*
          (Real.sqrt (648*Real.sqrt 3*Real.pi^3*(Λ^11*u^2)*δ))^3 := by gcongr
      _ = _ := by
        have e1 : (Λ^11*u^2)^(3/2 : ℝ) = Λ^(33/2 : ℝ)*v := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← half_pow (by positivity : 0 ≤ u^2),
            Real.sqrt_sq hv3.le, hv3', ← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]
          norm_num
        have e2 : δ^2 = Real.sqrt δ*δ^(3/2 : ℝ) := by
          rw [← half_pow hδ.le]
          calc δ^2 = (Real.sqrt δ*Real.sqrt δ)^2 := by rw [Real.mul_self_sqrt hδ.le]
            _ = _ := by ring
        rw [half_pow (by positivity), Real.mul_rpow (by positivity) hδ.le,
          Real.mul_rpow (by positivity) (by positivity), e1, e2]
        ring

end OpenRange
