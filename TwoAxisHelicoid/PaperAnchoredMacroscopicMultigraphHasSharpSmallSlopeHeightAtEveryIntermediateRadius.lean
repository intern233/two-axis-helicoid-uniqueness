import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
import TwoAxisHelicoid.ThinSlabUTSBasics
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Matrix Topology Filter Function
open scoped Matrix RealInnerProductSpace ContDiff
/-- Integration along the inner circle and the outgoing radial segment
retains the small slope in front of the outer radius. -/
theorem multigraph_height_difference_from_its_own_inner_anchor {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε s θ₀ : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε : 0 ≤ ε)
    (hρ₁ : 0 < ρ₁) (hs : ρ₁ < s) (hs₂ : s < ρ₂)
    (hθ₀1 : α < θ₀) (hθ₀2 : θ₀ < α + 2 * Real.pi * (N : ℝ))
    (hbase : |u ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ 3 * s)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) (hsw : Real.log s ≤ w.re) :
    |u w| ≤ 3*s + ε*(2*Real.pi*(N:ℝ)*s + Real.exp w.re) := by
  have hs_pos : 0 < s := hρ₁.trans hs
  set t₀ : ℝ := Real.log s
  have ht₀_gt : Real.log ρ₁ < t₀ := Real.log_lt_log hρ₁ hs
  have ht₀_lt : t₀ < Real.log ρ₂ := Real.log_lt_log hs_pos hs₂
  have hang : |u ((t₀ : ℂ) + (w.im : ℂ) * I) - u ((t₀ : ℂ) + (θ₀ : ℂ) * I)| ≤ ε*s*(2*Real.pi*(N:ℝ)) := by
    set L : ℝ := |w.im - θ₀|
    have hL_le : L ≤ 2 * Real.pi * (N : ℝ) := abs_le.mpr ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
    by_cases hL0 : L = 0
    · rw [sub_eq_zero.mp (abs_eq_zero.mp hL0), sub_self, abs_zero]; positivity
    · have hL_pos : 0 < L := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hL0)
      set dir : ℝ := (w.im - θ₀) / L
      have hdir_abs : |dir| = 1 := by rw [abs_div, abs_of_pos hL_pos, div_self hL_pos.ne']
      let γ : ℝ → ℂ := fun τ => (t₀ : ℂ) + ((θ₀ + τ * dir : ℝ) : ℂ) * I
      have hγ_mem (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) : γ τ ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
        have h0 : τ / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hτ.1 hL_pos.le, (div_le_one hL_pos).mpr hτ.2⟩
        have hrew : θ₀ + τ * dir = (1 - τ / L) * θ₀ + (τ / L) * w.im := by
          dsimp only [dir]; field_simp [hL_pos.ne']; ring
        refine ⟨by simp [γ]; exact ht₀_gt, by simp [γ]; exact ht₀_lt, ?_, ?_⟩
        · simp only [γ, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]
          rw [hrew]; nlinarith only [min_le_left θ₀ w.im, min_le_right θ₀ w.im, lt_min hθ₀1 hw.2.2.1, h0.1, h0.2]
        · simp only [γ, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]
          rw [hrew]; nlinarith only [le_max_left θ₀ w.im, le_max_right θ₀ w.im, max_lt hθ₀2 hw.2.2.2, h0.1, h0.2]
      have hderiv (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) L) :
          HasDerivAt (fun x => u (γ x)) (dir * fderiv ℝ u (γ τ) I) τ := by
        have hdu := (mg.smooth _ (hγ_mem τ hτ)).differentiableAt (by simp)
        have hγd : HasDerivAt γ (dir • I) τ := by
          have h1 : HasDerivAt (fun x : ℝ => θ₀ + x * dir) dir τ := by
            simpa using ((hasDerivAt_id τ).mul_const dir).const_add θ₀
          have h2 : HasDerivAt γ ((dir : ℂ) * I) τ := by
            simpa [γ] using (h1.ofReal_comp.mul_const I).const_add (t₀ : ℂ)
          rwa [← Complex.real_smul] at h2
        have hcomp := hdu.hasFDerivAt.comp_hasDerivAt τ hγd
        rwa [map_smul, smul_eq_mul] at hcomp
      have hspeed (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) L) : ‖dir * fderiv ℝ u (γ τ) I‖ ≤ ε * s := by
        rw [Real.norm_eq_abs, abs_mul, hdir_abs, one_mul]
        have hg := mg.gradient _ (hγ_mem τ (Ico_subset_Icc_self hτ))
        have hre : (γ τ).re = t₀ := by simp [γ]
        have hexp : Real.exp (2 * t₀) = s ^ 2 := by
          rw [show 2 * t₀ = t₀ * 2 by ring, Real.exp_mul, Real.exp_log hs_pos]; norm_num
        rw [hre, hexp] at hg
        apply abs_le_of_sq_le_sq _ (mul_nonneg hε hs_pos.le)
        nlinarith only [hg, sq_nonneg (fderiv ℝ u (γ τ) 1)]
      have hlip := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun τ hτ => (hderiv τ hτ).hasDerivWithinAt) hspeed L ⟨hL_pos.le, le_rfl⟩
      have hγ0 : γ 0 = (t₀ : ℂ) + (θ₀ : ℂ) * I := by simp [γ]
      have hγL : γ L = (t₀ : ℂ) + (w.im : ℂ) * I := by
        simp only [γ, dir]; congr 2; field_simp [hL_pos.ne']; ring
      rw [hγ0, hγL, sub_zero, Real.norm_eq_abs] at hlip
      calc _ ≤ ε * s * L := hlip
        _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
  have hrad : |u w - u ((t₀ : ℂ) + (w.im : ℂ) * I)| ≤ ε * (Real.exp w.re - s) := by
    let γ : ℝ → ℂ := fun t => (t : ℂ) + (w.im : ℂ) * I
    have hγ_mem (t : ℝ) (ht : t ∈ Icc t₀ w.re) : γ t ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
      ⟨by simp [γ]; exact lt_of_lt_of_le ht₀_gt ht.1, by simp [γ]; exact lt_of_le_of_lt ht.2 hw.2.1,
       by simp [γ]; exact hw.2.2.1, by simp [γ]; exact hw.2.2.2⟩
    have hderiv (t : ℝ) (ht : t ∈ Icc t₀ w.re) : HasDerivAt (fun x => u (γ x)) (fderiv ℝ u (γ t) 1) t := by
      have hdu := (mg.smooth _ (hγ_mem t ht)).differentiableAt (by simp)
      have hγd : HasDerivAt γ 1 t := by
        simpa [γ] using (hasDerivAt_id t).ofReal_comp.add_const ((w.im : ℂ) * I)
      exact hdu.hasFDerivAt.comp_hasDerivAt t hγd
    have hspeed (t : ℝ) (ht : t ∈ Icc t₀ w.re) : |fderiv ℝ u (γ t) 1| ≤ ε * Real.exp t := by
      have hg := mg.gradient _ (hγ_mem t ht)
      have hre : (γ t).re = t := by simp [γ]
      have hexp : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hre, hexp] at hg
      apply abs_le_of_sq_le_sq _ (by positivity); nlinarith only [hg, sq_nonneg (fderiv ℝ u (γ t) I)]
    have hplus : MonotoneOn (fun t => ε * Real.exp t + u (γ t)) (Icc t₀ w.re) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ w.re)
      · exact (continuous_const.mul Real.continuous_exp).continuousOn.add
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      · intro t ht; exact (((Real.hasDerivAt_exp t).const_mul ε).fun_add (hderiv t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht; have ht' := interior_subset ht
        rw [(((Real.hasDerivAt_exp t).const_mul ε).fun_add (hderiv t ht')).deriv]
        linarith [(abs_le.mp (hspeed t ht')).1]
    have hminus : MonotoneOn (fun t => ε * Real.exp t - u (γ t)) (Icc t₀ w.re) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ w.re)
      · exact (continuous_const.mul Real.continuous_exp).continuousOn.sub
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      · intro t ht; exact (((Real.hasDerivAt_exp t).const_mul ε).fun_sub (hderiv t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht; have ht' := interior_subset ht
        rw [(((Real.hasDerivAt_exp t).const_mul ε).fun_sub (hderiv t ht')).deriv]
        linarith [(abs_le.mp (hspeed t ht')).2]
    have hm1 := hplus (left_mem_Icc.mpr hsw) (right_mem_Icc.mpr hsw) hsw
    have hm2 := hminus (left_mem_Icc.mpr hsw) (right_mem_Icc.mpr hsw) hsw
    dsimp only at hm1 hm2
    rw [show γ w.re = w from Complex.re_add_im w, Real.exp_log hs_pos] at hm1 hm2
    exact abs_le.mpr ⟨by linarith only [hm1], by linarith only [hm2]⟩
  have h1 : |u w| ≤ |u w - u ((t₀ : ℂ) + (w.im : ℂ) * I)| +
      |u ((t₀ : ℂ) + (w.im : ℂ) * I) - u ((t₀ : ℂ) + (θ₀ : ℂ) * I)| +
      |u ((t₀ : ℂ) + (θ₀ : ℂ) * I)| := by
    have ha := abs_sub_le (u w) (u ((t₀ : ℂ) + (w.im : ℂ) * I)) (u ((t₀ : ℂ) + (θ₀ : ℂ) * I))
    have hb := abs_add_le (u w - u ((t₀ : ℂ) + (θ₀ : ℂ) * I)) (u ((t₀ : ℂ) + (θ₀ : ℂ) * I))
    rw [sub_add_cancel] at hb; linarith only [ha, hb]
  nlinarith only [h1, hrad, hang, hbase, mul_nonneg hε hs_pos.le]


theorem OriginalAnchoredBlowupGraph.height_le_of_inner_anchor {M:Type}[TopologicalSpace M][ChartedSpace ℂ M]
    {X:M→E3}{Y:M→Fin 3→ℝ}{p:M}{ℓ L ε b:ℝ}{N:ℕ}(G:OriginalAnchoredBlowupGraph X Y p ℓ L N ε b)
    (physical:∀v,X v=coordinateToEuclidean (Y v))(pos:0<ℓ)(outer:ℓ<L)(slope:0≤ε)
    {w:ℂ}(hw:w∈almostFlatLogRegion (ℓ/4) L G.α N)(radial:Real.log ℓ≤w.re):
    |G.u w|≤3*ℓ+ε*(2*Real.pi*(N:ℝ)*ℓ+Real.exp w.re):=by
  obtain ⟨θ,start,finish,near⟩:=G.inner_anchor
  let t:ℂ:=(Real.log ℓ:ℂ)+(θ:ℂ)*I
  have tin:t∈almostFlatLogRegion (ℓ/4) L G.α N:=by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [t]
    · exact Real.log_lt_log (by positivity) (by linarith)
    · exact Real.log_lt_log pos outer
    · exact start
    · exact finish
  have norm:‖coordinateToEuclidean (logarithmicGraph G.u t)‖=dist (X (G.Ψ t)) (X p):=by
    rw [←G.graph.graph t tin,orthogonal_coord_norm_eq G.graph.orthogonal,physical,physical,dist_eq_norm,map_sub]
  have base:|G.u t|≤3*ℓ:=by
    have v:=norm_coord_sq (logarithmicGraph G.u t)
    have bd:|G.u t|≤‖coordinateToEuclidean (logarithmicGraph G.u t)‖:=by
      apply abs_le_of_sq_le_sq _ (norm_nonneg _)
      change (G.u t)^2≤_ 
      rw [show (logarithmicGraph G.u t) 2=G.u t from rfl] at v
      nlinarith only [v,sq_nonneg ((logarithmicGraph G.u t) 0),sq_nonneg ((logarithmicGraph G.u t) 1)]
    exact bd.trans (norm.trans_le near.dist_le)
  exact multigraph_height_difference_from_its_own_inner_anchor G.graph slope (by positivity) (by linarith) outer start finish base hw radial
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalAnchoredBlowupGraph.height_le_of_inner_anchor

