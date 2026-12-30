import Blow

/-! Lemma 4.1: `∂₃w ≤ 0` outside a bounded Lipschitz inclusion. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

/-- Lipschitz domain: near every boundary point, `Ω` is the region above a Lipschitz graph in
    suitable linear coordinates. -/
def LipDom (Ω : Set V) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ) (g : (Fin 2 → ℝ) → ℝ) (K : NNReal),
    LipschitzWith K g ∧ ∀ᶠ x in 𝓝 p, (x ∈ Ω ↔ g (e x).1 < (e x).2)

theorem chart_frontier {Ω : Set V} (ho : IsOpen Ω) {e : V ≃L[ℝ] (Fin 2 → ℝ) × ℝ}
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) {x : V} (hx : x ∈ frontier Ω)
    (h : ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ g (e y).1 < (e y).2)) : (e x).2 = g (e x).1 := by
  have hn : x ∉ Ω := by rw [ho.frontier_eq] at hx; exact hx.2
  have h1 := h.self_of_nhds
  apply le_antisymm (not_lt.mp fun hh => hn (h1.mpr hh))
  by_contra hh
  rw [not_le] at hh
  have h2 : ∀ᶠ y in 𝓝 x, (e y).2 < g (e y).1 :=
    (isOpen_lt (by fun_prop) (by fun_prop) : IsOpen {y : V | (e y).2 < g (e y).1}).mem_nhds hh
  obtain ⟨y, hy, hyΩ⟩ := (mem_closure_iff_nhds.mp hx.1 _ (h.and h2))
  have a := hy.1.mp hyΩ
  have b := hy.2
  linarith

theorem LipDom.inner {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : LipDom Ω) :
    InnerBall Ω := by
  have hK : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let P : Set V → Prop := fun S => ∃ κ r₀ : ℝ, 0 < κ ∧ 0 < r₀ ∧ ∀ x ∈ S, x ∈ frontier Ω →
    ∀ r, 0 < r → r ≤ r₀ → ∃ y, ‖y - x‖ ≤ r ∧ ∀ z, ‖z - y‖ < κ * r → z ∈ Ω
  have hP : P (frontier Ω) := by
    refine hK.induction_on (p := P) ⟨1, 1, one_pos, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
      ?_ ?_ ?_
    · rintro s t hst ⟨κ, r₀, h1, h2, h3⟩
      exact ⟨κ, r₀, h1, h2, fun x hx => h3 x (hst hx)⟩
    · rintro s t ⟨κ, r, h1, h2, h3⟩ ⟨κ', r', h1', h2', h3'⟩
      refine ⟨min κ κ', min r r', by positivity, by positivity, fun x hx hxf ρ hρ hρr => ?_⟩
      rcases hx with hx | hx
      · obtain ⟨y, a, b⟩ := h3 x hx hxf ρ hρ (hρr.trans (min_le_left _ _))
        exact ⟨y, a, fun z hz => b z (hz.trans_le (by gcongr; exact min_le_left _ _))⟩
      · obtain ⟨y, a, b⟩ := h3' x hx hxf ρ hρ (hρr.trans (min_le_right _ _))
        exact ⟨y, a, fun z hz => b z (hz.trans_le (by gcongr; exact min_le_right _ _))⟩
    · intro p hp
      obtain ⟨e, g, K, hg, hev⟩ := h p hp
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      let A := ‖(e : V →L[ℝ] (Fin 2 → ℝ) × ℝ)‖ + 1
      let A' := ‖(e.symm : (Fin 2 → ℝ) × ℝ →L[ℝ] V)‖ + 1
      have hA : 0 < A := by positivity
      have hA' : 0 < A' := by positivity
      have heb : ∀ v, ‖e v‖ ≤ A * ‖v‖ := fun v =>
        ((e : V →L[ℝ] (Fin 2 → ℝ) × ℝ).le_opNorm v).trans (by gcongr; simp [A])
      have heb' : ∀ v, ‖e.symm v‖ ≤ A' * ‖v‖ := fun v =>
        ((e.symm : (Fin 2 → ℝ) × ℝ →L[ℝ] V).le_opNorm v).trans (by gcongr; simp [A'])
      let c := 1/A'
      have hc : 0 < c := by positivity
      let κ := min 1 (c/(2*A*(K+1)))
      have hκ : 0 < κ := by positivity
      refine ⟨Metric.ball p (δ/2) ∩ frontier Ω, ?_, κ, δ/4, hκ, by positivity, ?_⟩
      · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p (by positivity))) self_mem_nhdsWithin
      rintro x ⟨hx, -⟩ hxf r hr hrδ
      rw [mem_ball_iff_norm] at hx
      have hxe : (e x).2 = g (e x).1 := by
        apply chart_frontier ho hg.continuous hxf
        filter_upwards [Metric.ball_mem_nhds x (show 0 < δ/2 by positivity)] with y hy
        apply hball
        rw [mem_ball_iff_norm] at hy
        rw [dist_eq_norm]
        calc ‖y - p‖ = ‖(y - x) + (x - p)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ < δ := by linarith
      let v := e.symm ((0 : Fin 2 → ℝ), c*r)
      have hv : ‖v‖ ≤ r := by
        refine (heb' _).trans (le_of_eq ?_)
        rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos (by positivity),
          max_eq_right (by positivity)]
        simp only [c]; field_simp
      refine ⟨x + v, by simpa using hv, fun z hz => ?_⟩
      have hκr : κ*r ≤ r := by
        have : κ ≤ 1 := min_le_left _ _
        nlinarith
      have hzp : dist z p < δ := by
        rw [dist_eq_norm]
        calc ‖z - p‖ = ‖(z - (x+v)) + v + (x - p)‖ := by congr 1; abel
          _ ≤ ‖z - (x+v)‖ + ‖v‖ + ‖x - p‖ := norm_add₃_le
          _ < δ := by linarith
      rw [hball hzp]
      let u := z - (x + v)
      have hu : ‖e u‖ ≤ A*(κ*r) := (heb u).trans (by gcongr)
      have hu1 : ‖(e u).1‖ ≤ A*(κ*r) := (norm_fst_le _).trans hu
      have hu2 : ‖(e u).2‖ ≤ A*(κ*r) := (norm_snd_le _).trans hu
      have hez : e z = e x + ((0 : Fin 2 → ℝ), c*r) + e u := by
        have : z = x + v + u := by simp [u]
        conv_lhs => rw [this]
        rw [map_add, map_add]; simp [v]
      have h1 : (e z).1 = (e x).1 + (e u).1 := by rw [hez]; simp
      have h2 : (e z).2 = (e x).2 + c*r + (e u).2 := by rw [hez]; simp
      have h3 := hg.dist_le_mul ((e x).1 + (e u).1) (e x).1
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h3
      have h4 : (K:ℝ)*‖(e u).1‖ ≤ K*(A*(κ*r)) := by gcongr
      have h5 : (K+1)*(A*(κ*r)) ≤ c*r/2 := by
        have : κ ≤ c/(2*A*(K+1)) := min_le_right _ _
        calc (K+1)*(A*(κ*r)) ≤ (K+1)*(A*(c/(2*A*(K+1))*r)) := by gcongr
          _ = _ := by field_simp
      rw [h1, h2, hxe]
      have h6 := (abs_le.mp h3).2
      rw [Real.norm_eq_abs] at hu2
      have h7 := (abs_le.mp hu2).1
      have : 0 < c*r := by positivity
      linarith
  obtain ⟨κ, r₀, h1, h2, h3⟩ := hP
  exact ⟨κ, r₀, h1, h2, fun x hx => h3 x hx hx⟩

/-- Blow-up at the boundary: `∂₃w` cannot tend to a positive supremum there. -/
theorem no_boundary_sup {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩ : LipDom Ω) {M : ℝ} (hM : 0 < M)
    (hle : ∀ x ∉ closure Ω, d3 w x ≤ M) (F : Ultrafilter ℕ) (x y : ℕ → V) {p : V}
    (hp : p ∈ frontier Ω) (hy : ∀ j, y j ∈ frontier Ω) (hyp : Tendsto y F (𝓝 p))
    (hr : ∀ j, 0 < ‖x j - y j‖) (hr0 : Tendsto (fun j => ‖x j - y j‖) F (𝓝 0))
    (hfree : ∀ j z, ‖z - x j‖ < ‖x j - y j‖ → z ∉ Ω)
    (hlim : Tendsto (fun j => d3 w (x j)) F (𝓝 M)) : False := by
  have hBB := BB_pos
  have hne : closure Ω ≠ ∅ := nonempty_iff_ne_empty.mp ⟨p, hp.1⟩
  obtain ⟨L, r₂, hL, hr₂, hlip⟩ := H.lip hb (hΩ.inner ho hb) hne
  obtain ⟨e, g, K, hg, hev⟩ := hΩ p hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let r : ℕ → ℝ := fun j => ‖x j - y j‖
  let u : ℕ → V → ℝ := fun j X => (r j)⁻¹ * w (y j + r j • X)
  let γ : ℕ → (Fin 2 → ℝ) → ℝ := fun j v => (r j)⁻¹ * (g ((e (y j)).1 + r j • v) - (e (y j)).2)
  let X : ℕ → V := fun j => (r j)⁻¹ • (x j - y j)
  have hsmall : ∀ c : ℝ, 0 < c → ∀ R : ℝ, ∀ᶠ j in F, r j * R < c := by
    intro c hc R
    have : Tendsto (fun j => r j * R) F (𝓝 0) := by simpa using hr0.mul_const R
    exact this.eventually_lt_const hc
  have hyev : ∀ c : ℝ, 0 < c → ∀ᶠ j in F, ‖y j - p‖ < c := by
    intro c hc
    have := hyp.eventually (Metric.ball_mem_nhds p hc)
    filter_upwards [this] with j hj using mem_ball_iff_norm.mp hj
  -- chart valid in the rescaled ball
  have hchart : ∀ R : ℝ, ∀ᶠ j in F, ∀ X : V, ‖X‖ ≤ R →
      (y j + r j • X ∈ Ω ↔ γ j (e X).1 < (e X).2) := by
    intro R
    filter_upwards [hsmall (δ/2) (by positivity) R, hyev (δ/2) (by positivity)] with j h1 h2 X hX
    have hrj : 0 < r j := hr j
    rw [hball (by
      rw [dist_eq_norm]
      calc ‖y j + r j • X - p‖ = ‖r j • X + (y j - p)‖ := by congr 1; abel
        _ ≤ ‖r j • X‖ + ‖y j - p‖ := norm_add_le _ _
        _ < δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrj]
          have : r j * ‖X‖ ≤ r j * R := by gcongr
          linarith)]
    simp only [γ, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    rw [inv_mul_lt_iff₀ hrj]
    constructor <;> intro h <;> linarith
  obtain ⟨f, hfL, hfu⟩ := compact_limit F u L hL (by
    intro R
    filter_upwards [hsmall r₂ hr₂ R] with j h1 X X' hX hX'
    have hrj : 0 < r j := hr j
    have hd : ∀ X : V, ‖X‖ ≤ R → Metric.infDist (y j + r j • X) (closure Ω) ≤ r₂ := by
      intro X hX
      refine (Metric.infDist_le_dist_of_mem (hy j).1).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrj]
      have : r j * ‖X‖ ≤ r j * R := by gcongr
      linarith
    have h2 := hlip _ _ (hd X hX) (hd X' hX')
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hrj] at h2
    simp only [u]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hrj), inv_mul_le_iff₀ hrj]
    linarith) (Eventually.of_forall fun j => by
      simp only [u, smul_zero, add_zero]
      rw [H.zero_closure (hy j).1, mul_zero])
  obtain ⟨G, hGL, hGu⟩ := compact_limit F γ K K.2 (by
    intro R
    refine Eventually.of_forall fun j v v' _ _ => ?_
    have hrj : 0 < r j := hr j
    have h2 := hg.dist_le_mul ((e (y j)).1 + r j • v) ((e (y j)).1 + r j • v')
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hrj] at h2
    simp only [γ]
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.mpr hrj),
      inv_mul_le_iff₀ hrj]
    linarith) (by
      filter_upwards [hyev δ hδ] with j h1
      have : (e (y j)).2 = g (e (y j)).1 := by
        apply chart_frontier ho hg.continuous (hy j)
        have : ∀ᶠ z in 𝓝 (y j), dist z p < δ :=
          (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds
            (show dist (y j) p < δ by rwa [dist_eq_norm])
        filter_upwards [this] with z hz using hball hz
      simp only [γ, smul_zero, add_zero]
      rw [this, sub_self, mul_zero])
  have hGc : Continuous G := (LipschitzWith.of_dist_le_mul (K := K) (fun a b => by
    rw [Real.dist_eq, dist_eq_norm]; exact hGL a b)).continuous
  have hfc : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) (fun a b => by
    rw [Real.dist_eq, dist_eq_norm]; exact hfL a b)).continuous
  have hXn : ∀ j, ‖X j‖ = 1 := by
    intro j
    have hrj : 0 < r j := hr j
    simp only [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrj)]
    exact inv_mul_cancel₀ hrj.ne'
  obtain ⟨X₀, -, hX₀⟩ := (isCompact_closedBall (0:V) 1).ultrafilter_le_nhds (F.map X) (by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Eventually.of_forall fun j => by simp [hXn j]))
  have hX₀' : Tendsto X F (𝓝 X₀) := hX₀
  -- choose an ordinary sequence
  have hsel : ∀ n : ℕ, ∃ j, (∀ Y : V, ‖Y‖ ≤ n → |u j Y - f Y| ≤ 1/((n:ℝ)+1)) ∧
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ n → |γ j v - G v| ≤ 1/((n:ℝ)+1)) ∧
      (∀ Y : V, ‖Y‖ ≤ n → (y j + r j • Y ∈ Ω ↔ γ j (e Y).1 < (e Y).2)) ∧
      ‖X j - X₀‖ ≤ 1/((n:ℝ)+1) ∧ |d3 w (x j) - M| ≤ 1/((n:ℝ)+1) := by
    intro n
    have hn : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have h1 : ∀ᶠ j in F, ‖X j - X₀‖ < 1/((n:ℝ)+1) := by
      filter_upwards [hX₀'.eventually (Metric.ball_mem_nhds X₀ hn)] with j hj
        using mem_ball_iff_norm.mp hj
    have h2 : ∀ᶠ j in F, |d3 w (x j) - M| < 1/((n:ℝ)+1) := by
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds M hn)] with j hj
      exact (Real.dist_eq _ _ ▸ hj : |d3 w (x j) - M| < _)
    obtain ⟨j, a, b, c, d, e'⟩ := ((hfu n _ hn).and ((hGu n _ hn).and ((hchart n).and (h1.and h2)))).exists
    exact ⟨j, a, b, c, d.le, e'.le⟩
  choose σ s1 s2 s3 s4 s5 using hsel
  have hinv : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hge : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, R ≤ n := fun R =>
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R
  let U : ℕ → Set V := fun n => {Y | y (σ n) + r (σ n) • Y ∈ Ω}
  have hS : ∀ n, Sys (U n) (u (σ n)) := fun n => H.scale (y (σ n)) (hr (σ n))
  have hu0 : ∀ n, u (σ n) 0 = 0 := by
    intro n; simp only [u, smul_zero, add_zero]; rw [H.zero_closure (hy _).1, mul_zero]
  have hul : ∀ Y : V, Tendsto (fun n => u (σ n) Y) atTop (𝓝 (f Y)) := by
    intro Y
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hinv
    filter_upwards [hge ‖Y‖] with n hn
    rw [Real.dist_eq]; exact s1 n Y hn
  have hGl : ∀ v, Tendsto (fun n => γ (σ n) v) atTop (𝓝 (G v)) := by
    intro v
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hinv
    filter_upwards [hge ‖v‖] with n hn
    rw [Real.dist_eq]; exact s2 n v hn
  have hXl : Tendsto (fun n => X (σ n)) atTop (𝓝 X₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hinv
    rw [dist_eq_norm]; exact s4 n
  have hMl : Tendsto (fun n => d3 w (x (σ n))) atTop (𝓝 M) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hinv
    rw [Real.dist_eq]; exact s5 n
  have hinU : ∀ Y ∈ Up e G, ∀ᶠ n in atTop, Y ∈ U n := by
    intro Y hY
    filter_upwards [hge ‖Y‖, (hGl (e Y).1).eventually_lt_const hY] with n hn h2
    exact (s3 n Y hn).mpr h2
  have hbound : ∀ Y : V, ∀ᶠ n in atTop, |u (σ n) Y| ≤ L*‖Y‖ + 1 := by
    intro Y
    filter_upwards [hge ‖Y‖] with n hn
    have h1 := s1 n Y hn
    have h2 := s1 n 0 (by simp)
    have h3 := hfL Y 0
    have h0 : f 0 = 0 := tendsto_nhds_unique (hul 0) (by simp [hu0])
    rw [h0, sub_zero, sub_zero] at h3
    have h4 : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    calc |u (σ n) Y| = |(u (σ n) Y - f Y) + f Y| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have hub : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ Y : V, ‖Y‖ ≤ R → |u (σ n) Y| ≤ L*R + 1 := by
    intro R
    filter_upwards [hge R] with n hn Y hY
    have h1 := s1 n Y (hY.trans hn)
    have h3 := hfL Y 0
    have h0 : f 0 = 0 := tendsto_nhds_unique (hul 0) (by simp [hu0])
    rw [h0, sub_zero, sub_zero] at h3
    have h4 : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h5 : L*‖Y‖ ≤ L*R := by gcongr
    calc |u (σ n) Y| = |(u (σ n) Y - f Y) + f Y| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the limit system
  have hSf : Sys (Up e G) f := by
    refine ⟨(Up_open e hGc).measurableSet, hfc, fun Y hY => ?_, fun φ hφ => ?_⟩
    · refine tendsto_nhds_unique (hul Y) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hinU Y hY] with n hn
      exact ((hS n).zero Y hn).symm
    · obtain ⟨hEc, hEs⟩ := hφ.el 1
      obtain ⟨_, B, _, hB, hbd⟩ := compact_bound hEc hEs
      have hE : Integrable (El 1 φ) := hEc.integrable_of_hasCompactSupport hEs
      have l1 : Tendsto (fun n => ∫ z, u (σ n) z * El 1 φ z) atTop (𝓝 (∫ z, f z * El 1 φ z)) := by
        apply tendsto_integral_filter_of_dominated_convergence (fun z => (L*B+1)*|El 1 φ z|)
        · exact Eventually.of_forall fun n => ((hS n).cont.mul hEc).aestronglyMeasurable
        · filter_upwards [hub B] with n hn
          refine Eventually.of_forall fun z => ?_
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hz : ‖z‖ ≤ B
          · have := hn z hz; gcongr
          · rw [(hbd z).2 (not_le.mp hz)]; simp
        · exact hE.abs.const_mul _
        · exact Eventually.of_forall fun z => (hul z).mul_const _
      have l2 : Tendsto (fun n => ∫ z in U n, pd 2 φ z) atTop (𝓝 (∫ z in Up e G, pd 2 φ z)) := by
        have hmU : ∀ n, MeasurableSet (U n) := fun n => (hS n).meas
        have e1 : ∀ n, ∫ z in U n, pd 2 φ z = ∫ z, (U n).indicator (pd 2 φ) z :=
          fun n => (integral_indicator (hmU n)).symm
        simp only [e1]
        rw [← integral_indicator (Up_open e hGc).measurableSet]
        apply tendsto_integral_of_dominated_convergence (fun z => |pd 2 φ z|)
        · exact fun n => ((hφ.pd 2).smooth.continuous.aestronglyMeasurable).indicator (hmU n)
        · exact (hφ.pd 2).integrable.abs
        · exact fun n => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _
        · filter_upwards [graph_null e hGc] with z hz
          rcases hz with hz | hz
          · rw [indicator_of_mem hz]
            apply tendsto_const_nhds.congr'
            filter_upwards [hinU z hz] with n hn
            rw [indicator_of_mem hn]
          · have hnU : z ∉ Up e G := fun h => absurd (show G (e z).1 < (e z).2 from h)
              (not_lt.mpr (le_of_lt (show (e z).2 < G (e z).1 from hz)))
            rw [indicator_of_notMem hnU]
            apply tendsto_const_nhds.congr'
            filter_upwards [hge ‖z‖, (hGl (e z).1).eventually_const_lt
              (show (e z).2 < G (e z).1 from hz)] with n hn h2
            rw [indicator_of_notMem]
            intro h; exact absurd ((s3 n z hn).mp h) (not_lt.mpr h2.le)
      refine tendsto_nhds_unique l1 (l2.neg.congr fun n => ?_)
      exact ((hS n).eqn φ hφ).symm
  -- derivatives converge
  have hDW : ∀ (t : ℝ), 0 < t → ∀ (Y : ℕ → V) (Y₀ : V), Tendsto Y atTop (𝓝 Y₀) →
      Tendsto (fun n => DW (u (σ n)) (Y n) t) atTop (𝓝 (DW f Y₀ t)) := by
    intro t ht Y Y₀ hY
    simp only [DW_eq _ _ ht]
    apply Tendsto.const_mul
    let R := ‖Y₀‖ + 1 + t*BB
    have hYb : ∀ᶠ n in atTop, ‖Y n‖ ≤ ‖Y₀‖ + 1 := by
      filter_upwards [hY.norm.eventually_lt_const (show ‖Y₀‖ < ‖Y₀‖ + 1 by linarith)] with n hn
        using hn.le
    apply tendsto_integral_filter_of_dominated_convergence (fun z => (L*R+1)*|e3 z|)
    · exact Eventually.of_forall fun n =>
        (((hS n).cont.comp (by fun_prop : Continuous fun z : V => Y n + t • z)).mul
          e3_test.smooth.continuous).aestronglyMeasurable
    · filter_upwards [hub R, hYb] with n hn hYn
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz : ‖z‖ ≤ BB
      · have := hn (Y n + t • z) (by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          have : t*‖z‖ ≤ t*BB := by gcongr
          simp only [R]; linarith)
        gcongr
      · rw [BB_e3 (not_le.mp hz).le]; simp
    · exact e3_test.integrable.abs.const_mul _
    · refine Eventually.of_forall fun z => ?_
      apply Tendsto.mul_const
      have hYz : Tendsto (fun n => Y n + t • z) atTop (𝓝 (Y₀ + t • z)) := hY.add_const _
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1) + L*‖(Y n + t • z) - (Y₀ + t • z)‖) atTop (𝓝 0) := by
        have := hinv.add (((hYz.sub_const (Y₀ + t • z)).norm).const_mul L)
        simpa using this
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
      filter_upwards [hYb, hge (‖Y₀‖ + 1 + t*‖z‖)] with n hn h2
      have h3 := s1 n (Y n + t • z) (by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; linarith)
      rw [Real.dist_eq]
      calc _ = |(u (σ n) (Y n + t • z) - f (Y n + t • z)) + (f (Y n + t • z) - f (Y₀ + t • z))| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add h3 (hfL _ _)
  have hd3s : ∀ n (Y : V), d3 (u (σ n)) Y = d3 w (y (σ n) + r (σ n) • Y) := by
    intro n Y
    have hrj : 0 < r (σ n) := hr _
    unfold d3
    have e1 : (fun τ : ℝ => u (σ n) (Y + τ • ez)) =
        fun τ => (r (σ n))⁻¹ * (fun s : ℝ => w (y (σ n) + r (σ n) • Y + s • ez)) (r (σ n) * τ) := by
      ext τ; simp only [u, smul_add, smul_smul, add_assoc]
    rw [e1, deriv_const_mul_field]
    have e2 := deriv_comp_mul_left (r (σ n)) (fun s : ℝ => w (y (σ n) + r (σ n) • Y + s • ez)) 0
    rw [mul_zero, smul_eq_mul] at e2
    refine (congrArg _ e2).trans ?_
    rw [← mul_assoc, inv_mul_cancel₀ hrj.ne', one_mul]
  have hOU : ∀ z ∈ Dn e G, z ∉ Up e G := fun z hz h =>
    absurd (show G (e z).1 < (e z).2 from h) (not_lt.mpr (le_of_lt (show (e z).2 < G (e z).1 from hz)))
  have hO := Dn_open e hGc
  refine no_limit e hGc hSf hfL hM ?_ (p := X₀) ?_ ?_
  · -- upper bound
    intro Y hY
    obtain ⟨s, hs, hsO⟩ := Metric.isOpen_iff.mp hO Y hY
    have hcb : Metric.closedBall Y (s/2) ⊆ Dn e G :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsO
    have hKc := isCompact_closedBall Y (s/2)
    have hgap : Continuous fun z : V => G (e z).1 - (e z).2 := by fun_prop
    obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn ⟨Y, by simp; positivity⟩ hgap.continuousOn
    let c := G (e z₀).1 - (e z₀).2
    have hc : 0 < c := sub_pos.mpr (hcb hz₀)
    obtain ⟨R, hR⟩ := (hKc.image (e.continuous.fst)).isBounded.exists_norm_le
    let t := s/(4*BB)
    have ht : 0 < t := by positivity
    have hBt : BB*t < s/2 := by
      have : BB*t = s/4 := by simp only [t]; field_simp
      linarith
    have l1 := hDW t ht (fun _ => Y) Y tendsto_const_nhds
    have e1 : d3 f Y = DW f Y t := (hSf.d3_eq (s := s/2) (fun z hz => hOU z (hcb (by
      rw [mem_closedBall_iff_norm]; exact hz.le))) ht hBt).deriv
    rw [e1]
    refine le_of_tendsto l1 ?_
    filter_upwards [hge (‖Y‖ + s/2), hge R, hinv.eventually_lt_const hc] with n h1 h2 h3
    have hfr : ∀ z, ‖z - Y‖ < s/2 → z ∉ U n := by
      intro z hz hzU
      have hzc : z ∈ Metric.closedBall Y (s/2) := mem_closedBall_iff_norm.mpr hz.le
      have h4 : ‖z‖ ≤ n := by
        have := norm_sub_norm_le z Y; linarith
      have h5 := (s3 n z h4).mp hzU
      have h6 := abs_le.mp (s2 n (e z).1 ((hR _ ⟨z, hzc, rfl⟩).trans h2))
      have h7 : c ≤ G (e z).1 - (e z).2 := hmin hzc
      linarith
    rw [← ((hS n).d3_eq hfr ht hBt).deriv]
    change d3 (u (σ n)) Y ≤ M
    rw [hd3s]
    apply hle
    rw [mem_closure_iff_nhds]
    push Not
    have hrj : 0 < r (σ n) := hr _
    refine ⟨Metric.ball (y (σ n) + r (σ n) • Y) (r (σ n) * (s/2)), Metric.ball_mem_nhds _ (by positivity), ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hz2⟩
    rw [mem_ball_iff_norm] at hz1
    apply hfr ((r (σ n))⁻¹ • (z - y (σ n)))
    · have : (r (σ n))⁻¹ • (z - y (σ n)) - Y = (r (σ n))⁻¹ • (z - (y (σ n) + r (σ n) • Y)) := by
        rw [← sub_sub, smul_sub _ (z - y (σ n)), smul_smul, inv_mul_cancel₀ hrj.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrj), inv_mul_lt_iff₀ hrj]
      exact hz1
    · change y (σ n) + r (σ n) • (r (σ n))⁻¹ • (z - y (σ n)) ∈ Ω
      rw [smul_smul, mul_inv_cancel₀ hrj.ne', one_smul, add_sub_cancel]; exact hz2
  all_goals
    have hfreeX : ∀ n z, ‖z - X (σ n)‖ < 1 → z ∉ U n := by
      intro n z hz hzU
      have hrj : 0 < r (σ n) := hr _
      apply hfree (σ n) (y (σ n) + r (σ n) • z) _ hzU
      have : y (σ n) + r (σ n) • z - x (σ n) = r (σ n) • (z - X (σ n)) := by
        simp only [X]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hrj.ne', one_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hrj]
      change r (σ n) * _ < r (σ n)
      nlinarith
    have hfree0 : ∀ z, ‖z - X₀‖ < 1 → z ∉ Up e G := by
      intro z hz hzU
      have h1 : Tendsto (fun n => ‖z - X (σ n)‖) atTop (𝓝 ‖z - X₀‖) := (tendsto_const_nhds.sub hXl).norm
      obtain ⟨n, a, b⟩ := ((h1.eventually_lt_const hz).and (hinU z hzU)).exists
      exact hfreeX n z a b
  · change (e X₀).2 < G (e X₀).1
    by_contra hcon
    rw [not_lt] at hcon
    let v := e.symm ((0 : Fin 2 → ℝ), (1:ℝ))
    have hc : Continuous fun s : ℝ => X₀ + s • v := by fun_prop
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖(X₀ + s • v) - X₀‖ < 1 := by
      have : Tendsto (fun s : ℝ => ‖(X₀ + s • v) - X₀‖) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Continuous fun s : ℝ => ‖(X₀ + s • v) - X₀‖ := by fun_prop
        have := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      exact this.eventually_lt_const one_pos
    obtain ⟨s, hs1, hs2⟩ := (h1.and self_mem_nhdsWithin).exists
    have hs3 : (0:ℝ) < s := hs2
    apply hfree0 _ hs1
    change G (e (X₀ + s • v)).1 < (e (X₀ + s • v)).2
    simp only [v, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, smul_eq_mul, mul_one]
    linarith
  · let t := 1/(2*BB)
    have ht : 0 < t := by positivity
    have hBt : BB*t < 1 := by
      have : BB*t = 1/2 := by simp only [t]; field_simp
      linarith
    have e1 : d3 f X₀ = DW f X₀ t := (hSf.d3_eq hfree0 ht hBt).deriv
    rw [e1]
    refine tendsto_nhds_unique (hDW t ht _ _ hXl) (hMl.congr fun n => ?_)
    rw [← ((hS n).d3_eq (hfreeX n) ht hBt).deriv]
    change _ = d3 (u (σ n)) (X (σ n))
    have hrj : 0 < r (σ n) := hr _
    rw [hd3s]
    congr 1
    simp only [X]
    rw [smul_smul, mul_inv_cancel₀ hrj.ne', one_smul, add_sub_cancel]

end OpenRange
