import Near

/-! Step 4 of the proof of Theorem 1.2: the focal set lies in Ω. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem conv_shift (S : Set V) (x0 : V) (k : V → ℝ) (x : V) :
    conv (chi {y | y - x0 ∈ S}) k x = conv (chi S) k (x - x0) := by
  unfold Pole.conv
  rw [← integral_sub_right_eq_self (fun y => k (x - x0 - y) * chi S y) x0]
  congr 1; ext y
  have : x - x0 - (y - x0) = x - y := by abel
  rw [this]; rfl

theorem Ell_shift (x0 : V) (G : Mat) : Ell x0 G = {y | y - x0 ∈ EG G} := rfl

/-- points of the focal set are deep inside `E` -/
theorem focal_deep {G B : Mat} {s a : ℝ} (hN : Nrm G B s a) {G' : Mat} (hG' : G'.PosDef) {ε : ℝ}
    (hε : ∀ o, (1 - ε)*(hs G o)^2 ≤ (hs G' o)^2 ∧ (hs G' o)^2 ≤ (1 + ε)*(hs G o)^2)
    (h0 : 0 ≤ ε) (h1 : 4*(ε*a^2) ≤ s^2) {x0 : V} (hx0 : R x0 ≤ s^2/(16*a)) {x : V} (hx : x ∈ focal x0 G') :
    {y : V | R (y - x) < s^2/(16*a)} ⊆ EG G := by
  have hsp := hN.spos
  have ha : 0 < a := by linarith [hN.a1]
  have hsm : ∀ o, (hs G' o)^2 = o ⬝ᵥ (G' *ᵥ o) := fun o => by
    unfold hs; exact Real.sq_sqrt (by simpa using hG'.posSemidef.dotProduct_mulVec_nonneg o)
  have hform : ∀ o : V, o ⬝ᵥ ((G' - (s^2/2) • (1:Mat)) *ᵥ o) = (hs G' o)^2 - s^2/2*(R o)^2 := by
    intro o
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, dot_self_R, hsm, smul_eq_mul]
  have hE1 : ∀ o, ε*(hs G o)^2 ≤ s^2/4*(R o)^2 := by
    intro o
    have h2 : (hs G o)^2 ≤ (a*R o)^2 := by
      rw [hN.hh]; have := hN.hi o; have := R_nonneg (Bᵀ *ᵥ o); gcongr
    calc _ ≤ ε*(a*R o)^2 := by gcongr
      _ = (ε*a^2)*(R o)^2 := by ring
      _ ≤ _ := by gcongr; linarith
  have hlo : ∀ o, s*R o ≤ hs G o := fun o => by rw [hN.hh]; exact hN.lo o
  have hpd : (G' - (s^2/2) • (1:Mat)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun o ho => ?_
    · refine hG'.isHermitian.sub ?_
      unfold Matrix.IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_one]
    · rw [star_trivial, hform]
      have h2 := Pole.rpos ho
      have h3 := hE1 o
      have h4 : (s*R o)^2 ≤ (hs G o)^2 := by have := hlo o; have := R_nonneg o; gcongr
      have h5 := (hε o).1
      have : 0 < s^2*(R o)^2 := by positivity
      nlinarith
  have hD := hx _ hpd
  have hline : ∀ o : V, o ⬝ᵥ (x - x0) ≤ hs G o - s^2/(8*a)*R o := by
    intro o
    have hr : s^2/(8*a) ≤ s := by
      rw [div_le_iff₀ (by positivity)]; have := hN.s1; have := hN.a1; nlinarith
    have hr0 := R_nonneg o
    have h5 : 0 ≤ hs G o - s^2/(8*a)*R o := by
      have := hlo o; nlinarith
    apply abs_le_of_sq_le_sq' _ h5 |>.2
    have hcs := CS hpd o (x - x0)
    have h6 : (hs (G' - (s^2/2) • (1:Mat)) o)^2 = (hs G' o)^2 - s^2/2*(R o)^2 := by
      rw [← hform]; unfold hs
      exact Real.sq_sqrt (by simpa using hpd.posSemidef.dotProduct_mulVec_nonneg o)
    rw [h6] at hcs
    have h7 : 0 ≤ (hs G' o)^2 - s^2/2*(R o)^2 := by rw [← h6]; positivity
    have h8 := hcs.trans (mul_le_of_le_one_right h7 hD)
    refine h8.trans ?_
    have h9 := hE1 o
    have h10 := (hε o).2
    have h11 : hs G o ≤ a*R o := by rw [hN.hh]; exact hN.hi o
    have h12 : 2*(hs G o)*(s^2/(8*a)*R o) ≤ s^2/4*(R o)^2 := by
      calc _ ≤ 2*(a*R o)*(s^2/(8*a)*R o) := by gcongr
        _ = _ := by field_simp; ring
    nlinarith [sq_nonneg (s^2/(8*a)*R o)]
  intro y hy
  have hy' : R (y - x) < s^2/(16*a) := hy
  change y ⬝ᵥ (G⁻¹ *ᵥ y) < 1
  by_contra hc
  have hc' : 1 ≤ y ⬝ᵥ (G⁻¹ *ᵥ y) := not_lt.mp hc
  let o := G⁻¹ *ᵥ y
  have ho1 : o ⬝ᵥ y = y ⬝ᵥ (G⁻¹ *ᵥ y) := dotProduct_comm _ _
  have hGo : G *ᵥ o = y := by
    simp only [o]; rw [mulVec_mulVec, mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hN.pd.det_pos.ne'), one_mulVec]
  have ho : o ≠ 0 := by
    intro h; rw [h, zero_dotProduct] at ho1; linarith
  have ho2 : (hs G o)^2 = y ⬝ᵥ (G⁻¹ *ᵥ y) := by
    unfold hs; rw [Real.sq_sqrt (by simpa using hN.pd.posSemidef.dotProduct_mulVec_nonneg o), hGo, ho1]
  have hh1 : 1 ≤ hs G o := by
    by_contra h; have h0 : 0 ≤ hs G o := Real.sqrt_nonneg _
    have := not_le.mp h; nlinarith
  have hRo := Pole.rpos ho
  have cs : ∀ v : V, o ⬝ᵥ v ≤ R o * R v := fun v => by
    apply abs_le_of_sq_le_sq' _ (mul_nonneg (R_nonneg _) (R_nonneg _)) |>.2
    rw [mul_pow]; exact dot_CS _ _
  have e : o ⬝ᵥ y = o ⬝ᵥ (x - x0) + o ⬝ᵥ (y - x) + o ⬝ᵥ x0 := by
    rw [← dotProduct_add, ← dotProduct_add]; congr 1; abel
  have f1 := hline o
  have f2 := cs (y - x)
  have f3 := cs x0
  have f4 : R o * R (y - x) < R o * (s^2/(16*a)) := by gcongr
  have f5 : R o * R x0 ≤ R o * (s^2/(16*a)) := by gcongr
  have f6 : s^2/(8*a) = 2*(s^2/(16*a)) := by field_simp; ring
  rw [f6] at f1
  have : (hs G o)^2 < hs G o := by rw [ho2, ← ho1, e]; linarith
  nlinarith

/-- the numbers -/
theorem numbers {a s ϱ r W : ℝ} (ha : 1/2 ≤ a) (hs : 0 < s) (hsa : 3/(4*Real.pi) ≤ s*a^2) (hϱ : 0 < ϱ) (hr : ϱ*a^6 = r) (hr1 : r ≤ 1)
    (hW : 0 < W) (hWr : 2048*W*r ≤ 1) :
    1/s^2 ≤ 25*a^4 ∧ ϱ ≤ 64*r ∧ W*(ϱ^2*a^4) ≤ 1 ∧ W*(ϱ^2*a) ≤ 1 ∧ W*(ϱ^2*a^7) ≤ 1 ∧ W*(ϱ^2*a^10) ≤ 1 ∧ W*(ϱ*a^5) ≤ 1 ∧
      W*(ϱ^(7/4:ℝ)*a^10) ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hp := Real.pi_pos
  have hr0 : 0 < r := by rw [← hr]; positivity
  have i : ∀ n : ℕ, 1 ≤ 2^n*a^n := fun n => by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have hr2 : r^2 ≤ r := by nlinarith
  have hWr' : W*r ≤ 1/2048 := by linarith
  -- a general comparison
  have key : ∀ (X : ℝ) (n : ℕ), 0 ≤ X → X*a^n ≤ r → n ≤ 11 → W*X ≤ 1 := by
    intro X n hX hXn hn
    have h1 : X ≤ 2048*r := by
      have h2 : (2:ℝ)^n ≤ 2^11 := pow_le_pow_right₀ (by norm_num) hn
      calc X = X*1 := (mul_one X).symm
        _ ≤ X*(2^n*a^n) := by gcongr; exact i n
        _ = 2^n*(X*a^n) := by ring
        _ ≤ 2^11*r := by gcongr
        _ = _ := by norm_num
    calc W*X ≤ W*(2048*r) := by gcongr
      _ ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h1 : 1/5 ≤ s*a^2 := by
      refine le_trans ?_ hsa
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have := Real.pi_lt_d2; linarith
    have : (1/5)^2 ≤ (s*a^2)^2 := by gcongr
    nlinarith
  · have := i 6
    calc ϱ = ϱ*1 := (mul_one _).symm
      _ ≤ ϱ*(2^6*a^6) := by gcongr
      _ = _ := by rw [← hr]; ring
  · refine key _ 8 (by positivity) (le_trans (le_of_eq ?_) hr2) (by norm_num); rw [← hr]; ring
  · refine key _ 11 (by positivity) (le_trans (le_of_eq ?_) hr2) (by norm_num); rw [← hr]; ring
  · refine key _ 5 (by positivity) (le_trans (le_of_eq ?_) hr2) (by norm_num); rw [← hr]; ring
  · refine key _ 2 (by positivity) (le_trans (le_of_eq ?_) hr2) (by norm_num); rw [← hr]; ring
  · refine key _ 1 (by positivity) (le_of_eq ?_) (by norm_num); rw [← hr]; ring
  · have h1 : ϱ^(7/4:ℝ)*a^10 ≤ 2*r := by
      have h0 : 0 ≤ ϱ^(7/4:ℝ) := by positivity
      apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      have h2 : (ϱ^(7/4:ℝ))^4 = ϱ^7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hϱ.le, ← Real.rpow_natCast]; norm_num
      have h3 : (ϱ^(7/4:ℝ)*a^10)^4*a^2 = r^7 := by rw [mul_pow, h2, ← hr]; ring
      have h4 : r^7 ≤ r^4 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
      calc _ = (ϱ^(7/4:ℝ)*a^10)^4*1 := (mul_one _).symm
        _ ≤ (ϱ^(7/4:ℝ)*a^10)^4*(2^2*a^2) := by gcongr; exact i 2
        _ = 4*r^7 := by rw [← h3]; ring
        _ ≤ (2*r)^4 := by nlinarith [pow_pos hr0 4]
    calc _ ≤ W*(2*r) := by gcongr
      _ ≤ 1 := by linarith

/-- Theorem 1.2 for potentials, at volume 1 -/
theorem near_norm (δ0 : ℝ) : ∃ κ, 0 < κ ∧ ∀ c : ℝ, c < 0 → -1/(2*c) ≤ δ0 → ∀ (Ω : Set V), IsOpen Ω →
    Bornology.IsBounded Ω → LipDom Ω → Ω.Nonempty → volume Ω ≤ 2 → ∀ (p : V) (d : ℝ),
    (∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d) → ∀ (A : Mat) (b : V) (e : ℝ), Aᵀ = A →
    (∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) → ∀ (G B : Mat) (s a : ℝ), Nrm G B s a →
    ∀ ϱ, 0 < ϱ → ϱ*a^6 ≤ κ → volume (EG G \ Ω) ≤ ENNReal.ofReal (ϱ^3) → volume (Ω \ EG G) ≤ ENNReal.ofReal (ϱ^3) →
    ∃ (x0 : V) (G' : Mat), G'.PosDef ∧ Ω = Ell x0 G' := by
  obtain ⟨C2, hC2, st2⟩ := step2 δ0
  obtain ⟨C1, hC1, st1⟩ := step1 δ0
  obtain ⟨K, hK, st3⟩ := step3
  let D := 1 + 2*(1+2*|δ0|)
  have hD : 0 < D := by positivity
  let W := 1 + 1600 + 20000*(K*C2) + 320000*(C1*D)
  have hKC : 0 < K*C2 := by positivity
  have hCD : 0 < C1*D := by positivity
  have hW : 0 < W := by positivity
  refine ⟨1/(2048*W), by positivity, fun c hc hcδ Ω ho hb hL hn hv p d hF A b e hA hT G B s a hN ϱ hϱ hκ h1 h2 => ?_⟩
  have hsp := hN.spos
  have ha : 0 < a := by linarith [hN.a1]
  have hδ : 0 < -1/(2*c) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hr : 2048*W*(ϱ*a^6) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hκ; linarith
  have hW1 : 1601 ≤ W := by simp only [W]; linarith
  have hr0 : 0 < ϱ*a^6 := by positivity
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := numbers hN.a1 hsp hN.sa hϱ rfl (by nlinarith) hW hr
  have hϱ1 : ϱ ≤ 1/10 := by nlinarith
  have hϱ3 : ϱ^3 ≤ 1/1000 := by
    calc ϱ^3 ≤ (1/10)^3 := by gcongr
      _ = _ := by norm_num
  obtain ⟨q1, q2, q3⟩ := st2 c hc hcδ Ω ho hb A b e hA hT G B s a hN ϱ hϱ hϱ3 h1 h2
  let m := C2*ϱ^2
  have hm : 0 < m := by positivity
  have w1 : 20000*(K*C2) ≤ W := by simp only [W]; linarith
  have w2 : 320000*(C1*D) ≤ W := by simp only [W]; linarith
  have sm : ∀ X, 0 ≤ X → W*X ≤ 1 → 20000*(K*C2)*X ≤ 1 := fun X hX h => (mul_le_mul_of_nonneg_right w1 hX).trans h
  have n0' : 1 ≤ 25*a^4*s^2 := by rw [div_le_iff₀ (by positivity)] at n0; exact n0
  have toS : ∀ X, 0 ≤ X → X*(25*a^4) ≤ 1 → X ≤ s^2 := fun X hX h => by
    calc X = X*1 := (mul_one X).symm
      _ ≤ X*(25*a^4*s^2) := by gcongr
      _ = (X*(25*a^4))*s^2 := by ring
      _ ≤ 1*s^2 := by gcongr
      _ = _ := one_mul _
  obtain ⟨G', x0, θ, hθ, hG', hQ, hAm, hε, hx0⟩ := st3 _ hδ G B s a hN A b e m hA hm q1 q2 q3
    (toS _ (by positivity) (by have := sm _ (by positivity) n2; simp only [m]; nlinarith [mul_pos hKC (show 0 < ϱ^2*a^4 by positivity)]))
    (by have := sm _ (by positivity) n3; simp only [m]; nlinarith [mul_pos hKC (show 0 < ϱ^2*a by positivity)])
  have hms : m/s^2 ≤ C2*ϱ^2*(25*a^4) := by
    calc m/s^2 = C2*ϱ^2*(1/s^2) := by simp only [m]; ring
      _ ≤ _ := by gcongr
  have hdeep := fun x (hx : x ∈ focal x0 G') => focal_deep hN hG' hε (by positivity)
    (toS _ (by positivity) (by
      have a1 := sm _ (by positivity) n4
      have a2 := sm _ (by positivity) n5
      calc 4*(K*(m*a + m/s^2)*a^2)*(25*a^4) ≤ 4*(K*(m*a + C2*ϱ^2*(25*a^4))*a^2)*(25*a^4) := by gcongr
        _ = 100*(K*C2*(ϱ^2*a^7)) + 2500*(K*C2*(ϱ^2*a^10)) := by simp only [m]; ring
        _ ≤ 1 := by linarith))
    (hx0.trans (by
      rw [le_div_iff₀ (by positivity)]
      refine toS _ (by positivity) ?_
      have a2 := sm _ (by positivity) n5
      calc _ ≤ K*(a*(C2*ϱ^2*(25*a^4)))*(16*a)*(25*a^4) := by gcongr
        _ = 10000*(K*C2*(ϱ^2*a^10)) := by ring
        _ ≤ 1 := by linarith [mul_pos hKC (show 0 < ϱ^2*a^10 by positivity)])) hx
  refine ⟨x0, G', hG', focal_pot ho hb hL hn hc hF hT (θ := θ) ⟨hG', hθ, fun x hx => ?_⟩ fun x hx => subset_closure ?_⟩
  · rw [hQ x, TT_kap hc.ne, Ell_shift, conv_shift, EG_in hδ.le hG' (x := x - x0) (le_of_lt hx)]; ring
  · refine st1 c hc hcδ Ω ho hb hL hn hv p d hF A b e hA hT (2*(1+2*(-1/(2*c)))) hAm (EG G) ϱ hϱ (by linarith) h1 x
      (s^2/(16*a)) ?_ ?_ (hdeep x hx)
    · rw [le_div_iff₀ (by positivity)]
      refine toS _ (by positivity) ?_
      have : 1601*(ϱ*a^5) ≤ 1 := le_trans (by gcongr) n6
      calc _ = 1600*(ϱ*a^5) := by ring
        _ ≤ 1 := by linarith [show 0 < ϱ*a^5 by positivity]
    · have g1 : 1 + 2*(1+2*(-1/(2*c))) ≤ D := by simp only [D]; linarith [le_abs_self δ0]
      have g0 : 0 < ϱ^(7/4:ℝ)*a^10 := by positivity
      have g2 : 320000*(C1*D)*(ϱ^(7/4:ℝ)*a^10) ≤ 1 := (mul_le_mul_of_nonneg_right w2 g0.le).trans n7
      have g3 : 0 < (s^2/(16*a))^2 := by positivity
      calc C1*(1 + 2*(1+2*(-1/(2*c))))*ϱ^(7/4:ℝ) ≤ C1*D*ϱ^(7/4:ℝ) := by gcongr
        _ = C1*D*ϱ^(7/4:ℝ)*1*1 := by ring
        _ ≤ C1*D*ϱ^(7/4:ℝ)*(25*a^4*s^2)*(25*a^4*s^2) := by gcongr
        _ = 160000*(C1*D)*(ϱ^(7/4:ℝ)*a^10)*(s^2/(16*a))^2 := by field_simp; ring
        _ ≤ 1/2*(s^2/(16*a))^2 := by gcongr; linarith
        _ < _ := by linarith

end OpenRange
