import TwoAxisHelicoid.PaperCurvatureControlOnlyInShrinkingRelativeWindowsAlongAnInitialOrderedGraphGeneratesAllMaterialTrapezoidsOnTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace
/-- A sufficiently flat ordered graph with curvature control localized along its central turns generates every finite trapezoid. -/
theorem a_small_initial_slope_and_curvature_control_only_near_the_original_reference_graph_give_every_finite_material_trapezoid
    (S : PaperSurface) {C : ℝ} (c1 : 1 ≤ C) :
    ∃ C₁bar : ℝ, 1 ≤ C₁bar ∧ ∀ {M_sh : ℝ}, 1 ≤ M_sh → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {y : S.carrier} {s R_loc t C₂ x_0 x_right ε : ℝ} {N : ℕ}
    (_hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (_hs : 0 < s) (_hε : ε ≤ ε₀)
    (_hC₂ : 8 ≤ C₂) (_ht : 0 < t) (_hRloc : 64*C₂*t<R_loc)
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_gV : ℂ → S.carrier} {u_g : ℂ → ℝ},
    let Ω := almostFlatLogRegion (s/4) (R_loc/(2*C₂)) (-(2*Real.pi*(N:ℝ))) N
    ∀ (_orth : ∀v w,T_sc v ⬝ᵥ T_sc w=v ⬝ᵥ w)
    (_graph : ∀z∈Ω,T_sc (S.position (Ψ_gV z)-S.position y)=logarithmicGraph u_g z)
    (_smooth : SublinearSepMinimalGraph u_g Ω)
    (_slope : ∀z∈Ω,‖utsMgSlope u_g z‖≤ε)
    (_htGraph : ∀z∈Ω,|u_g z| ≤ 3*s+ε*Real.exp z.re)
    (_ordered : ∀z∈Ω,z+logarithmicGraphStep∈Ω → sublinearSepSeparation u_g z<0)
    (_hxlo : Real.log (100*s) ≤ x_0) (_hxx : x_0<x_right) (_hxhi : x_right≤Real.log (t/4))
    (_tube : ∀z∈Ω,x_0≤z.re → z.re≤x_right → ∀b:S.carrier,
      dist (coordinateToEuclidean (S.position b)) (coordinateToEuclidean (S.position (Ψ_gV z))) ≤ Real.exp z.re/(1000*C) →
      surfaceCurvatureScale S.position b ≤ 4*C/Real.exp z.re)
    (k : ℕ),
    let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
    let c := pstarSCSlope M_sh
    let δ_EP : ℝ := 1 / (32000 * C₁bar)
    let Δφ : ℝ := δ_EP / 4
    let T_k : Set ℂ := {z : ℂ | x_0 ≤ z.re ∧ z.re ≤ x_right ∧
      -(2 * Real.pi * (N : ℝ) - 2) ≤ z.im ∧ z.im ≤ -Real.pi + (k : ℝ) * Δφ ∧
      z.im ≤ c * (z.re - x_0)}
    let U_k : Set ℂ := ⋃ w ∈ T_k, ball w δ_EP
    ∃ (Φ_k : ℂ → S.carrier) (u_k : ℂ → ℝ),
      (∀ z ∈ U_k, T_sc (S.position (Φ_k z) - S.position y) = logarithmicGraph u_k z) ∧
      SublinearSepMinimalGraph u_k U_k ∧
      (∀ z ∈ U_k, z + logarithmicGraphStep ∈ U_k → sublinearSepSeparation u_k z < 0) ∧
      (∀ z ∈ U_k, z ∈ Ω_g → Φ_k z = Ψ_gV z ∧ u_k z = u_g z)  := by
  obtain ⟨Cb,cb,graphs⟩ := curvature_control_only_near_the_initial_graph_generates_arbitrarily_long_ordered_material_trapezoids S c1
  refine ⟨Cb,cb,?_⟩
  intro M hm
  obtain ⟨B,bp,gr⟩ := graphs hm
  let ε₀ := min (1/1000) (B/(2*Real.pi))
  have pi0 := Real.pi_pos
  have e0 : 0<ε₀ := lt_min (by norm_num) (div_pos bp (by positivity))
  refine ⟨ε₀,e0,?_⟩
  intro y s R t C₂ x₀ xr ε N hN hs hε hc₂ ht hr T ψ u Ω ortho graph gm slope height ordered xlo xlt xhi clear k
  have eps := hε.trans (min_le_left _ _)
  have eB : ε*(2*Real.pi) ≤ B := (le_div_iff₀ (by positivity)).mp (hε.trans (min_le_right _ _))
  apply gr hN hs eps hc₂ ht hr ortho graph gm slope height ordered xlo xlt xhi _ _ k
  · intro x hx
    let _ : T2Space S.carrier := S.closedEmbedding.isEmbedding.t2Space
    let a : ℂ := (x:ℂ)+(-(3*Real.pi):ℂ)*I
    have op : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
    have posC : 0<C₂ := by linarith only [hc₂]
    have xs : Real.log (s/4)<x := (Real.log_lt_log (by positivity) (by linarith only [hs] : s/4<100*s)).trans_le (xlo.trans hx.1)
    have xt : t/4 < R/(2*C₂) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hr,mul_pos ht posC])
    have xR : x<Real.log (R/(2*C₂)) := (hx.2.trans xhi).trans_lt (Real.log_lt_log (by positivity) xt)
    have n4 : (4:ℝ)≤N := by linarith only [hN,utsGrowthSheets_gt_ten]
    have seg (j:ℝ)(hj:j∈Icc (0:ℝ) 1) : a+(j:ℂ)*((a+logarithmicGraphStep)-a)∈Ω := by
      have hre : (a+(j:ℂ)*((a+logarithmicGraphStep)-a)).re=x := by simp [a,logarithmicGraphStep]
      have him : (a+(j:ℂ)*((a+logarithmicGraphStep)-a)).im= -(3*Real.pi)+j*(2*Real.pi) := by simp [a,logarithmicGraphStep]
      exact ⟨hre ▸ xs,hre ▸ xR,by rw [him];nlinarith only [mul_le_mul_of_nonneg_right n4 pi0.le,mul_nonneg hj.1 pi0.le,pi0],by rw [him];nlinarith only [mul_le_mul_of_nonneg_right hj.2 pi0.le,pi0]⟩
    have e_nonneg := (norm_nonneg _).trans (slope _ (seg 0 ⟨le_rfl,zero_le_one⟩))
    have bnd := (pstar_surface_log_graph_segment_dist S.physicalInducedMetric S.closedEmbedding.isEmbedding S.smooth (fun _ _ _=>rfl) S.regular_charts y ortho op gm.smooth graph e_nonneg seg (fun j hj=>slope _ (seg j hj))).1
    have normstep : ‖logarithmicGraphStep‖=2*Real.pi := by simp [logarithmicGraphStep,abs_of_pos pi0]
    simp only [add_sub_cancel_left,normstep,Complex.add_re,sublinear_sep_step_re,add_zero,max_self] at bnd
    change -(u (a+logarithmicGraphStep)-u a) ≤ B*Real.exp x
    have ae : a.re=x := by simp [a]
    rw [ae] at bnd
    exact (neg_le_abs _).trans (bnd.trans (by nlinarith only [mul_le_mul_of_nonneg_right eB (Real.exp_pos x).le]))
  · exact clear
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_small_initial_slope_and_curvature_control_only_near_the_original_reference_graph_give_every_finite_material_trapezoid
