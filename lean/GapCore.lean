import Cone

/-! The gap estimate: contact-point part. Everything is in coordinates centred at the
    enclosing ellipsoid `{x | x ⬝ᵥ H *ᵥ x < 1}` with `G = H⁻¹`. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal
noncomputable section
namespace OpenRange
open Pole (R)
abbrev M := JohnV4.M

def Q (H : M) (z : V) : ℝ := z ⬝ᵥ (H *ᵥ z)

theorem Q_nonneg {H : M} (hp : H.PosDef) (z : V) : 0 ≤ Q H z := by
  have := hp.posSemidef.dotProduct_mulVec_nonneg z
  simpa [Q] using this

theorem form_symm {H : M} (hp : H.PosDef) (x y : V) : x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := by
  have hs : H.transpose = H := by simpa using hp.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

theorem form_cs {H : M} (hp : H.PosDef) (x y : V) : (x ⬝ᵥ (H *ᵥ y))^2 ≤ Q H x * Q H y := by
  have h : ∀ t : ℝ, 0 ≤ Q H y * (t*t) + (2*(x ⬝ᵥ (H *ᵥ y))) * t + Q H x := by
    intro t
    have h0 := Q_nonneg hp (x + t • y)
    have e : Q H (x + t • y) = Q H y * (t*t) + (2*(x ⬝ᵥ (H *ᵥ y))) * t + Q H x := by
      simp only [Q, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, form_symm hp y x]
      ring
    rwa [e] at h0
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem coord_sq {H G : M} (hp : H.PosDef) (hi : H * G = 1) (z : V) (j : Fin 3) :
    (z j)^2 ≤ G j j * Q H z := by
  let e : V := Pi.single j 1
  have h1 : H *ᵥ (G *ᵥ e) = e := by rw [mulVec_mulVec, hi, one_mulVec]
  have h2 := form_cs hp z (G *ᵥ e)
  have h3 : z ⬝ᵥ (H *ᵥ (G *ᵥ e)) = z j := by rw [h1]; simp [e]
  have h4 : Q H (G *ᵥ e) = G j j := by
    unfold Q
    rw [h1]
    simp [e, Matrix.col_apply]
  rw [h3, h4] at h2
  linarith

/-- `b = n·(p-y)` for a contact point `p`. -/
def supp (H : M) (p z : V) : ℝ := (H *ᵥ p) ⬝ᵥ z

theorem supp_eq {H : M} (hp : H.PosDef) (p z : V) : supp H p z = p ⬝ᵥ (H *ᵥ z) := by
  rw [supp, dotProduct_comm, form_symm hp]

theorem Q_le_supp {H : M} (hp : H.PosDef) {p y : V} (h : Q H p = 1) (hy : Q H y < 1) :
    Q H (p-y) ≤ 2 * supp H p (p-y) := by
  have e1 : Q H (p-y) = Q H p + Q H y - 2*(p ⬝ᵥ (H *ᵥ y)) := by
    simp only [Q, mulVec_sub, sub_dotProduct, dotProduct_sub, form_symm hp y p]
    ring
  have e2 : supp H p (p-y) = Q H p - p ⬝ᵥ (H *ᵥ y) := by
    rw [supp_eq hp, mulVec_sub, dotProduct_sub]; rfl
  rw [e1, e2, h]; linarith

theorem supp_pos {H : M} (hp : H.PosDef) {p y : V} (h : Q H p = 1) (hy : Q H y < 1) :
    0 < supp H p (p-y) := by
  have hne : p - y ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0] at h
    linarith
  have h1 : 0 < Q H (p-y) := by simpa [Q] using hp.dotProduct_mulVec_pos hne
  linarith [Q_le_supp hp h hy]

theorem supp_sq {H : M} (hp : H.PosDef) {p z : V} (h : Q H p = 1) :
    (supp H p z)^2 ≤ Q H z := by
  have := form_cs hp p z
  rwa [← supp_eq hp, h, one_mul] at this

/-- Second moments with weight `b` (inequality (3.4) of the paper, one coordinate at a time). -/
theorem moment {I : Type} [Fintype I] {H G : M} (hp : H.PosDef) (hi : H * G = 1)
    {w : I → ℝ} {p : I → V} (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hc : ∀ i, Q H (p i) = 1) (h0 : ∀ j, ∑ i, w i * p i j = 0)
    (h2 : ∀ j k, ∑ i, w i * (p i j * p i k) = G j k / 3)
    (y : V) (hy : Q H y < 1) (j : Fin 3) (hG : 0 < G j j) :
    G j j / 18 ≤ ∑ i, w i * (supp H (p i) (p i - y) * ((p i - y) j)^2) := by
  let X : I → ℝ := fun i => ((p i - y) j)^2
  let m := ∑ i, w i * X i
  have hm : m = G j j / 3 + (y j)^2 := by
    have : ∀ i, w i * X i = w i * (p i j * p i j) - 2 * y j * (w i * p i j) + (y j)^2 * w i := by
      intro i; simp only [X, Pi.sub_apply]; ring
    simp only [m, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h0, h1, h2]
    ring
  have hj : m^2 ≤ ∑ i, w i * (X i)^2 := by
    have h : 0 ≤ ∑ i, w i * (X i - m)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
    have e : ∑ i, w i * (X i - m)^2 = ∑ i, w i * (X i)^2 - 2*m*(∑ i, w i * X i) + m^2*∑ i, w i := by
      have h3 (i) : w i * (X i - m)^2 = w i * (X i)^2 - 2*m*(w i * X i) + m^2*w i := by ring
      simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e, h1] at h
    change 0 ≤ _ - 2*m*m + _ at h
    linarith
  have hk : ∑ i, w i * (X i)^2 ≤ 2 * G j j * ∑ i, w i * (supp H (p i) (p i - y) * X i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := coord_sq hp hi (p i - y) j
    have b := Q_le_supp hp (hc i) hy
    have c : X i ≤ 2 * G j j * supp H (p i) (p i - y) := by
      change ((p i - y) j)^2 ≤ _
      nlinarith
    have d : 0 ≤ X i := sq_nonneg _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c d) (hw i).le
    calc w i * (X i)^2 = w i * (X i * X i) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hmm : (G j j / 3)^2 ≤ m^2 := by
    rw [hm]; apply pow_le_pow_left₀ (by positivity); nlinarith [sq_nonneg (y j)]
  have : (G j j / 3)^2 ≤ 2 * G j j * ∑ i, w i * (supp H (p i) (p i - y) * X i) :=
    hmm.trans (hj.trans hk)
  have h3 : G j j * (G j j/18) ≤ G j j * ∑ i, w i * (supp H (p i) (p i - y) * X i) := by nlinarith
  exact le_of_mul_le_mul_left h3 hG

/-- A symmetric set meets an open half space in at most half its volume. -/
theorem half {C : Set V} (hC : MeasurableSet C) (hs : ∀ z, z ∈ C → -z ∈ C) (n : V) {κ : ℝ}
    (hv : volume C ≤ ENNReal.ofReal (2*κ)) :
    volume (C ∩ {z | 0 < n ⬝ᵥ z}) ≤ ENNReal.ofReal κ := by
  let A := C ∩ {z | 0 < n ⬝ᵥ z}
  have hm : MeasurableSet {z : V | 0 < n ⬝ᵥ z} := by
    apply measurableSet_lt measurable_const
    unfold dotProduct; fun_prop
  have hA : MeasurableSet A := hC.inter hm
  have hneg : volume (Neg.neg ⁻¹' A) = volume A :=
    (Measure.measurePreserving_neg (volume : Measure V)).measure_preimage hA.nullMeasurableSet
  have hd : Disjoint A (Neg.neg ⁻¹' A) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩
    simp only [mem_ofPred_eq, dotProduct_neg] at h1 h2
    linarith
  have hsub : A ∪ (Neg.neg ⁻¹' A) ⊆ C := by
    rintro z (h | h)
    · exact h.1
    · simpa using hs _ h.1
  have h := (measure_mono hsub).trans hv
  rw [measure_union hd (hA.preimage measurable_neg), hneg, ← two_mul,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

/-- The estimate for one angular factor `φ`; it is used with `φ = 1 - z₃²/|z|²` and
    with `φ = z₃²/|z|²`. -/
theorem core {I : Type} [Fintype I] {H : M} (hp : H.PosDef)
    {w : I → ℝ} {p : I → V} (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hc : ∀ i, Q H (p i) = 1) {D : Set V} (hD : MeasurableSet D)
    (hDf : volume D ≠ ⊤) (hDE : ∀ y ∈ D, Q H y < 1)
    (φ : V → ℝ) (hφm : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hφs : ∀ r : ℝ, 0 < r → ∀ z, φ (r • z) = φ z) (hφn : ∀ z, φ (-z) = φ z)
    {θ s l m κ : ℝ} (hθ : 0 < θ) (hs : 0 < s) (hl : 0 < l) (hm : 0 < m) (hκ : 0 ≤ κ)
    (hsH : ∀ z, s^2 * Q H z ≤ (R z)^2)
    (hlen : ∀ i, ∀ y ∈ D, R (p i - y) ≤ l)
    (hmom : ∀ y ∈ D, m ≤ ∑ i, w i * (supp H (p i) (p i - y) * (φ (p i - y) * (R (p i - y))^2)))
    (hcap : volume ({z | φ z < 2*θ} ∩ {z | R z < 1}) ≤ ENNReal.ofReal (2*κ))
    (hint : ∀ i, IntegrableOn (fun y => supp H (p i) (p i - y) / (R (p i - y))^3 *
      (φ (p i - y) - θ)) D)
    (hzero : ∑ i, w i * ∫ y in D, supp H (p i) (p i - y) / (R (p i - y))^3 *
      (φ (p i - y) - θ) = 0) :
    volume.real D ≤ 2*κ*(Real.sqrt (4*θ*l^5/(s*m)))^3 := by
  let β := m/(2*l^5)
  let A := θ/s
  let B := β/2
  have hβ : 0 < β := by positivity
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let K : I → Set V := fun i => {z | φ z < 2*θ} ∩ {z | 0 < (H *ᵥ p i) ⬝ᵥ z}
  have hKm (i) : MeasurableSet (K i) := by
    apply (measurableSet_lt hφm measurable_const).inter
    apply measurableSet_lt measurable_const
    unfold dotProduct; fun_prop
  have hKs (i) : ∀ r : ℝ, 0 < r → ∀ z, z ∈ K i ↔ r • z ∈ K i := by
    intro r hr z
    simp only [K, mem_inter_iff, mem_ofPred_eq, hφs r hr, dotProduct_smul, smul_eq_mul,
      mul_pos_iff_of_pos_left hr]
  have hKv (i) : volume (K i ∩ {z | R z < 1}) ≤ ENNReal.ofReal κ := by
    have := half (C := {z | φ z < 2*θ} ∩ {z | R z < 1})
      ((measurableSet_lt hφm measurable_const).inter (measurableSet_lt R_meas measurable_const))
      (by rintro z ⟨a,b⟩; exact ⟨by simpa [hφn] using a, by simpa [R_neg] using b⟩)
      (H *ᵥ p i) hcap
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext z; simp only [K, mem_inter_iff]; tauto
  let F : V → ℝ := fun z => max (A/(R z)^2 - B) 0
  have hF0 (z) : 0 ≤ F z := le_max_right _ _
  have hFm : Measurable F := by have := R_meas; unfold F; fun_prop
  let f : I → V → ℝ := fun i y => (K i).indicator F (p i - y)
  have hf0 (i y) : 0 ≤ f i y := indicator_nonneg (fun z _ => hF0 z) _
  have hfm (i) : Measurable (f i) := (hFm.indicator (hKm i)).comp (measurable_const.sub measurable_id)
  let X := 2*κ*(Real.sqrt A)^3/Real.sqrt B
  have hX : 0 ≤ X := by positivity
  have hfl (i) : ∫⁻ y in D, ENNReal.ofReal (f i y) ≤ ENNReal.ofReal X := by
    calc ∫⁻ y in D, ENNReal.ofReal (f i y) ≤ ∫⁻ y, ENNReal.ofReal (f i y) :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z, ENNReal.ofReal ((K i).indicator F z) :=
          lintegral_sub_left_eq_self (fun z => ENNReal.ofReal ((K i).indicator F z)) (p i)
      _ = ∫⁻ z in K i, ENNReal.ofReal (F z) := by
          rw [← lintegral_indicator (hKm i)]
          apply lintegral_congr
          intro z
          by_cases h : z ∈ K i <;> simp [h]
      _ ≤ _ := coneInt (hKs i) hκ hA hB (hKv i)
  have hfi (i) : IntegrableOn (f i) D := by
    refine ⟨(hfm i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hf0 i))]
    exact (hfl i).trans_lt ENNReal.ofReal_lt_top
  have hfr (i) : ∫ y in D, f i y ≤ X := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hf0 i))
      (hfm i).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hX (hfl i)
  -- pointwise lower bound
  have hpt : ∀ y ∈ D, B - ∑ i, w i * f i y ≤
      ∑ i, w i * (supp H (p i) (p i - y) / (R (p i - y))^3 * (φ (p i - y) - θ)) := by
    intro y hy
    have key (i) : supp H (p i) (p i - y) * (φ (p i - y) * (R (p i - y))^2) / (2*l^5)
        - (f i y + B) ≤ supp H (p i) (p i - y) / (R (p i - y))^3 * (φ (p i - y) - θ) := by
      set z := p i - y with hz
      set b := supp H (p i) z with hb
      have hbpos : 0 < b := supp_pos hp (hc i) (hDE y hy)
      have hQ : 0 < Q H z := lt_of_lt_of_le (by positivity) (supp_sq hp (hc i) (z := z))
      have hR : 0 < R z := by
        have h2 := hsH z
        have : 0 < (R z)^2 := lt_of_lt_of_le (by positivity) h2
        refine (R_nonneg z).lt_of_ne' fun h => ?_
        rw [h] at this; norm_num at this
      have hbR : s*b ≤ R z := by
        apply le_of_sq_le_sq _ hR.le
        have := supp_sq hp (hc i) (z := z)
        calc (s*b)^2 = s^2*b^2 := by ring
          _ ≤ s^2*Q H z := by gcongr
          _ ≤ _ := hsH z
      have hRl : R z ≤ l := hlen i y hy
      have e1 : b*(φ z*(R z)^2)/(2*l^5) ≤ b/(R z)^3*(φ z/2) := by
        have : b/(R z)^3*(φ z/2) = b*(φ z*(R z)^2)/(2*(R z)^5) := by field_simp
        rw [this]
        have := hφ0 z
        gcongr
      rcases lt_or_ge (φ z) (2*θ) with h | h
      · have hmem : z ∈ K i := ⟨h, hbpos⟩
        have hf : f i y = F z := by
          change (K i).indicator F (p i - y) = _
          rw [← hz, indicator_of_mem hmem]
        have hF : A/(R z)^2 ≤ f i y + B := by
          rw [hf]; have := le_max_left (A/(R z)^2 - B) 0
          change _ ≤ max _ _ + B; linarith
        have e2 : θ*(b/(R z)^3) ≤ A/(R z)^2 := by
          have : A/(R z)^2 = θ*(R z/s/(R z)^3) := by simp only [A]; field_simp
          rw [this]
          have : b ≤ R z/s := by rw [le_div_iff₀ hs]; linarith
          gcongr
        have e3 : 0 ≤ b/(R z)^3*(φ z/2) := by have := hφ0 z; positivity
        nlinarith
      · have e2 : b/(R z)^3*(φ z/2) ≤ b/(R z)^3*(φ z - θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        have := hf0 i y
        linarith
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (key i) (hw i).le
    refine le_trans ?_ hs1
    have e : ∑ i, w i * (supp H (p i) (p i - y) * (φ (p i - y) * (R (p i - y))^2) / (2*l^5)
        - (f i y + B)) = (∑ i, w i * (supp H (p i) (p i - y) * (φ (p i - y) * (R (p i - y))^2)))
          / (2*l^5) - ∑ i, w i * f i y - B * ∑ i, w i := by
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1]
    have : β ≤ (∑ i, w i * (supp H (p i) (p i - y) * (φ (p i - y) * (R (p i - y))^2)))/(2*l^5) := by
      apply div_le_div_of_nonneg_right (hmom y hy) (by positivity)
    have : B = β - B := by simp only [B]; ring
    linarith
  have hmain := setIntegral_mono_on (s := D) (μ := volume)
    ((integrableOn_const hDf).sub (integrable_finsetSum _ fun i _ => (hfi i).const_mul (w i)))
    (integrable_finsetSum _ fun i _ => (hint i).const_mul (w i)) hD
    (f := fun y => B - ∑ i, w i * f i y) (by simpa using hpt)
  rw [integral_sub (integrableOn_const hDf)
      (integrable_finsetSum _ fun i _ => (hfi i).const_mul (w i)),
    integral_finsetSum _ (fun i _ => (hfi i).const_mul (w i)),
    integral_finsetSum _ (fun i _ => (hint i).const_mul (w i))] at hmain
  simp only [integral_const_mul, setIntegral_const, smul_eq_mul] at hmain
  rw [hzero] at hmain
  have hsum : ∑ i, w i * ∫ y in D, f i y ≤ X := by
    calc _ ≤ ∑ i, w i * X := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfr i) (hw i).le
      _ = X := by rw [← Finset.sum_mul, h1, one_mul]
  have hfin : volume.real D * B ≤ X := by linarith
  have hR0 : Real.sqrt (4*θ*l^5/(s*m)) = Real.sqrt A / Real.sqrt B := by
    rw [← Real.sqrt_div hA.le]
    congr 1
    simp only [A, B, β]; field_simp; ring
  rw [hR0]
  have hsB := Real.sqrt_pos.mpr hB
  have hBB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB.le
  rw [← le_div_iff₀ hB] at hfin
  refine hfin.trans (le_of_eq ?_)
  simp only [X]
  rw [div_pow]
  nth_rewrite 2 [← hBB]
  field_simp

end OpenRange
