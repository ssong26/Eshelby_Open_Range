import Hold

/-! Steps 1 and 2 of the proof of Theorem 1.2. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff Pointwise
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

/-! ### bounds for `P_G` -/
theorem PP_abs {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (i j : Fin 3) : |PP δ G i j| ≤ (PP δ G).trace := by
  have hp := Real.pi_pos
  have h1 := coord_int hδ hG i j
  have e : (PP δ G).trace = Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt δ o * ((R o)^2/(hs G o)^3) := by
    have : ∀ o : V, wt δ o * ((R o)^2/(hs G o)^3) = ∑ k, wt δ o * (o k * o k/(hs G o)^3) := by
      intro o; rw [R_sq, Fin.sum_univ_three]; ring
    simp only [this]
    rw [integral_finsetSum _ fun k _ => coord_int hδ hG k k, Finset.mul_sum]; rfl
  have i2 : Integrable fun o : V => wt δ o * ((R o)^2/(hs G o)^3) := by
    have : ∀ o : V, wt δ o * ((R o)^2/(hs G o)^3) = ∑ k, wt δ o * (o k * o k/(hs G o)^3) := by
      intro o; rw [R_sq, Fin.sum_univ_three]; ring
    simp only [this]; exact integrable_finsetSum _ fun k _ => coord_int hδ hG k k
  rw [e]
  change |Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt δ o * (o i * o j/(hs G o)^3)| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le i2 (Eventually.of_forall fun o => ?_)
  have h0 : 0 ≤ hs G o := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg hδ o), abs_div, abs_of_nonneg (pow_nonneg h0 3), abs_mul]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg hδ o)
  apply div_le_div_of_nonneg_right _ (pow_nonneg h0 3)
  calc |o i| * |o j| ≤ R o * R o := mul_le_mul (coord_le_R o i) (coord_le_R o j) (abs_nonneg _) (R_nonneg _)
    _ = _ := (pow_two _).symm

theorem PP_mono {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (i : Fin 3) : 0 ≤ PP 0 G i i ∧ PP 0 G i i ≤ PP δ G i i := by
  have hp := Real.pi_pos
  have h0 : ∀ o, 0 ≤ hs G o := fun o => Real.sqrt_nonneg _
  have h1 : ∀ o : V, 0 ≤ o i * o i/(hs G o)^3 := fun o => div_nonneg (mul_self_nonneg _) (pow_nonneg (h0 o) 3)
  constructor
  · change 0 ≤ Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt 0 o * (o i * o i/(hs G o)^3)
    exact mul_nonneg (by positivity) (integral_nonneg fun o => mul_nonneg (wt_nonneg le_rfl o) (h1 o))
  · change Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt 0 o * (o i * o i/(hs G o)^3) ≤
      Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt δ o * (o i * o i/(hs G o)^3)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine integral_mono (coord_int le_rfl hG i i) (coord_int hδ hG i i) fun o => ?_
    apply mul_le_mul_of_nonneg_right _ (h1 o)
    unfold wt
    apply mul_le_mul_of_nonneg_right _ (Ga_pos 1 o).le
    have : 0 ≤ 2*δ*(o 2)^2 := by positivity
    linarith

theorem PP_tr {δ : ℝ} (hδ : 0 < δ) {G : Mat} (hG : G.PosDef) : 2*(PP δ G).trace = 1 + 4*δ*PP 0 G 2 2 := by
  let c := -1/(2*δ)
  have hc : c < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hcδ : -1/(2*c) = δ := by simp only [c]; field_simp
  have hE := (EG_open G)
  have hb := EG_bdd hG
  have hρ := chi_density hE.measurableSet hb
  let A0 := PP 0 G
  have q0 : ∀ x ∈ EG G, conv (chi (EG G)) Pole.n x = quad A0 0 (-tau 0 G) x := by
    intro x hx
    have hx' : x ⬝ᵥ (G⁻¹ *ᵥ x) < 1 := hx
    rw [kap_n, EG_in le_rfl hG hx'.le]; unfold quad; rw [zero_dotProduct]; ring
  have hF : ∀ x ∈ EG G, conv (chi (EG G)) Pole.f x = (fun k => A0 2 k + A0 k 2) ⬝ᵥ x + 0 := by
    intro x hx
    have h1 := GeminiEshelbyV4.hasDerivAt_conv_n hρ x
    have h2 := (quad_line A0 0 (-tau 0 G) 2 x).congr_of_eventuallyEq
      ((line_mem (EG_open G) hx 2).mono fun t ht => q0 _ ht)
    rw [h1.unique h2]
    simp only [mulVec, vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply]; ring
  have hK : ∀ x ∈ EG G, TT c (chi (EG G)) x + quad (PP δ G) 0 (-tau δ G) x = 0 := by
    intro x hx
    have hx' : x ⬝ᵥ (G⁻¹ *ᵥ x) < 1 := hx
    rw [TT_kap hc.ne, hcδ, EG_in hδ.le hG hx'.le]; unfold quad; rw [zero_dotProduct]; ring
  have h := theta_trace hE hb hF hc.ne hK ⟨0, by change (0:V) ⬝ᵥ _ < 1; simp⟩
  have e : (A0 2 2 + A0 2 2)/c = -(4*δ*PP 0 G 2 2) := by simp only [c, A0]; field_simp; ring
  rw [e] at h; linarith

theorem PP_bound {δ : ℝ} (hδ : 0 < δ) {G : Mat} (hG : G.PosDef) (i j : Fin 3) : |PP δ G i j| ≤ 1 + 2*δ := by
  have h1 := PP_tr (δ := 1/8) (by norm_num) hG
  have h2 := PP_tr hδ hG
  have m := fun i => PP_mono (δ := 1/8) (by norm_num) hG i
  have h3 := PP_abs hδ.le hG i j
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at h1 h2 h3
  have := m 0; have := m 1; have := m 2
  have : PP 0 G 2 2 ≤ 2/3 := by linarith [(m 0).1, (m 0).2, (m 1).1, (m 1).2, (m 2).1, (m 2).2]
  have : 4*δ*PP 0 G 2 2 ≤ 4*δ*(2/3) := by gcongr
  linarith

/-! ### a quadratic polynomial that is small on most of the unit ball -/
theorem unit_ball_vol : volume {z : V | R z < 1} = ENNReal.ofReal (4*Real.pi/3) := ball

theorem ball_vol {r : ℝ} (hr : 0 < r) (x : V) : volume {z : V | R (z - x) < r} = ENNReal.ofReal (r^3*(4*Real.pi/3)) := by
  have h1 : {z : V | R (z - x) < r} = (fun z => z + x) '' (r • {z : V | R z < 1}) := by
    ext z; constructor
    · intro h
      refine ⟨z - x, ⟨r⁻¹ • (z - x), ?_, ?_⟩, sub_add_cancel z x⟩
      · change R (r⁻¹ • (z - x)) < 1
        rw [R_smul _ _ (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]; exact h
      · simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      change R (r • v + x - x) < r
      have hv' : R v < 1 := hv
      rw [add_sub_cancel_right, R_smul _ _ hr]; nlinarith
  rw [h1]
  have h2 : volume ((fun z => z + x) '' (r • {z : V | R z < 1})) = volume (r • {z : V | R z < 1}) := by
    rw [image_add_right]; exact measure_preimage_add_right _ _ _
  rw [h2, Measure.addHaar_smul, unit_ball_vol]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]

theorem R_tri : ∀ a b : V, R (a + b) ≤ R a + R b := by
  intro a b
  apply abs_le_of_sq_le_sq' _ (add_nonneg (R_nonneg a) (R_nonneg b)) |>.2
  have h1 := dot_CS a b
  have h2 : a ⬝ᵥ b ≤ R a * R b := by
    apply abs_le_of_sq_le_sq' _ (mul_nonneg (R_nonneg a) (R_nonneg b)) |>.2
    rw [mul_pow]; exact h1
  have h3 := R_sq (a+b); have h4 := R_sq a; have h5 := R_sq b
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply] at h2 h3
  nlinarith

theorem quad_small {M : Mat} (hM : Mᵀ = M) {β : V} {p0 ε : ℝ} {S : Set V}
    (hS : volume ({v : V | R v < 1} \ S) ≤ ENNReal.ofReal (1/200)) (h : ∀ v ∈ S, R v < 1 → |quad M β p0 v| ≤ ε) :
    (∀ i j, |M i j| ≤ 400*ε) ∧ (∀ i, |β i| ≤ 1000*ε) ∧ |p0| ≤ 1000*ε := by
  let N := {v : V | R v < 1} \ S
  let t : ℝ := 1/8
  let e : Fin 3 → V := fun i => Pi.single i 1
  let w : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → V := fun o => match o with
    | none => 0
    | some (Sum.inl i) => t • e i
    | some (Sum.inr q) => t • e q.1 + t • e q.2
  have hw : ∀ o v, R v < 1/4 → R (v + w o) < 1 := by
    have he : ∀ i, R (t • e i) = t := by
      intro i
      rw [R_smul _ _ (by norm_num : (0:ℝ) < t)]
      have : R (e i) = 1 := by
        unfold Pole.R; rw [Real.sqrt_eq_one]; fin_cases i <;> simp [e, Fin.sum_univ_three]
      rw [this, mul_one]
    have tri := R_tri
    have ht : t = 1/8 := rfl
    rintro (_ | (i | q)) v hv
    · change R (v + 0) < 1; rw [add_zero]; linarith
    · have := tri v (t • e i); rw [he, ht] at this; exact this.trans_lt (by linarith)
    · have := tri v (t • e q.1 + t • e q.2)
      have h2 := tri (t • e q.1) (t • e q.2); rw [he, he, ht] at h2
      exact this.trans_lt (by rw [ht]; linarith)
  -- a good base point
  obtain ⟨v, hv, hgood⟩ : ∃ v : V, R v < 1/4 ∧ ∀ o, v + w o ∈ S := by
    by_contra hh
    push Not at hh
    have hsub : {v : V | R (v - 0) < 1/4} ⊆ ⋃ o, (fun v => v + w o) ⁻¹' N := by
      intro v hv
      have hv' : R v < 1/4 := by simpa using hv
      obtain ⟨o, ho⟩ := hh v hv'
      exact mem_iUnion.mpr ⟨o, hw o v hv', ho⟩
    have h1 := (measure_mono hsub).trans (measure_iUnion_fintype_le volume _)
    simp only [measure_preimage_add_right] at h1
    rw [ball_vol (by norm_num), Finset.sum_const, Finset.card_univ] at h1
    have hc : Fintype.card (Option (Fin 3 ⊕ (Fin 3 × Fin 3))) = 13 := by simp
    rw [hc] at h1
    have h2 : ENNReal.ofReal ((1/4)^3*(4*Real.pi/3)) ≤ ENNReal.ofReal (13*(1/200)) := by
      refine h1.trans ?_
      rw [nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
      gcongr
      simp
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
    have := Real.pi_gt_d2
    norm_num at h2; linarith
  have hq : ∀ o, |quad M β p0 (v + w o)| ≤ ε := fun o => h _ (hgood o) (hw o v hv)
  have q0 := hq none
  have q1 : ∀ i, |quad M β p0 (v + t • e i)| ≤ ε := fun i => hq (some (Sum.inl i))
  have q2 : ∀ i j, |quad M β p0 (v + (t • e i + t • e j))| ≤ ε := fun i j => hq (some (Sum.inr (i, j)))
  change |quad M β p0 (v + 0)| ≤ ε at q0
  rw [add_zero] at q0
  have hsym : ∀ i j, M i j = M j i := fun i j => by conv_lhs => rw [← hM, transpose_apply]
  have e1 : ∀ u : V, quad M β p0 (v + u) = quad M β p0 v + (2*(u ⬝ᵥ (M *ᵥ v)) + β ⬝ᵥ u) + u ⬝ᵥ (M *ᵥ u) := by
    intro u; unfold quad
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply]
    rw [hsym 1 0, hsym 2 0, hsym 2 1]; ring
  have f1 : ∀ i, quad M β p0 (v + t • e i) = quad M β p0 v + t*(2*(M *ᵥ v) i + β i) + t^2*M i i := by
    intro i; rw [e1]; simp only [e, smul_dotProduct, dotProduct_smul, mulVec_smul, single_one_dotProduct, mulVec_single_one,
      dotProduct_single_one, smul_eq_mul, Matrix.col_apply]; ring
  have f2 : ∀ i j, quad M β p0 (v + (t • e i + t • e j)) = quad M β p0 v + t*(2*(M *ᵥ v) i + β i) + t*(2*(M *ᵥ v) j + β j) +
      t^2*(M i i + M j j + 2*M i j) := by
    intro i j; rw [e1]
    simp only [e, smul_dotProduct, dotProduct_smul, mulVec_smul, single_one_dotProduct, mulVec_single_one, add_dotProduct, dotProduct_add,
      mulVec_add, dotProduct_single_one, smul_eq_mul, Matrix.col_apply]
    rw [hsym j i]; ring
  have ht : t = 1/8 := rfl
  have b0 := abs_le.mp q0
  have hMb : ∀ i j, |M i j| ≤ 128*ε := by
    intro i j
    have a1 := abs_le.mp (q1 i); have a2 := abs_le.mp (q1 j); have a3 := abs_le.mp (q2 i j)
    rw [f1] at a1 a2; rw [f2] at a3
    rw [ht] at a1 a2 a3
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b0.1, b0.2]
  have hε : 0 ≤ ε := (abs_nonneg _).trans q0
  have hvj : ∀ j, |v j| ≤ 1/4 := fun j => (coord_le_R v j).trans hv.le
  have hMv : ∀ i, |(M *ᵥ v) i| ≤ 96*ε := by
    intro i
    have : ∀ j, |M i j * v j| ≤ 32*ε := fun j => by
      rw [abs_mul]
      calc |M i j| * |v j| ≤ (128*ε)*(1/4) := mul_le_mul (hMb i j) (hvj j) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    have c0 := abs_le.mp (this 0); have c1 := abs_le.mp (this 1); have c2 := abs_le.mp (this 2)
    rw [abs_le]; constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
  have hβ : ∀ i, |β i| ≤ 224*ε := by
    intro i
    have a1 := abs_le.mp (q1 i); rw [f1, ht] at a1
    have a2 := abs_le.mp (hMv i); have a3 := abs_le.mp (hMb i i)
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b0.1, b0.2]
  refine ⟨fun i j => (hMb i j).trans (by linarith), fun i => (hβ i).trans (by linarith), ?_⟩
  have t1 : ∀ i, |v i * (M *ᵥ v) i| ≤ 24*ε := fun i => by
    rw [abs_mul]
    calc |v i| * |(M *ᵥ v) i| ≤ (1/4)*(96*ε) := mul_le_mul (hvj i) (hMv i) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have t2 : ∀ i, |β i * v i| ≤ 56*ε := fun i => by
    rw [abs_mul]
    calc |β i| * |v i| ≤ (224*ε)*(1/4) := mul_le_mul (hβ i) (hvj i) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have q : quad M β p0 v = v 0*(M *ᵥ v) 0 + v 1*(M *ᵥ v) 1 + v 2*(M *ᵥ v) 2 + (β 0*v 0 + β 1*v 1 + β 2*v 2) + p0 := by
    unfold quad; simp only [dotProduct, Fin.sum_univ_three]
  rw [q] at b0
  have a0 := abs_le.mp (t1 0); have a1 := abs_le.mp (t1 1); have a2 := abs_le.mp (t1 2)
  have c0 := abs_le.mp (t2 0); have c1 := abs_le.mp (t2 1); have c2 := abs_le.mp (t2 2)
  rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, b0.1, b0.2]

end OpenRange
