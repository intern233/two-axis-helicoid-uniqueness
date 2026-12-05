import TwoAxisHelicoid.PaperOneActualInitialOrderedMultigraphOnAnUnmarkedOriginalEndWithQuadraticCurvatureDecayContinuesToArbitrarilyLongLogarithmicTrapezoids
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace
/-- Only a sufficiently small initial slope, genuine height bound, strict turn order and physical clearance from the compact core are required to generate all finite stages of the logarithmic trapezoid. -/
theorem one_sufficiently_flat_ordered_multigraph_on_an_end_with_quadratic_curvature_decay_extends_across_every_material_logarithmic_trapezoid
    (S : PaperSurface) {C A : ℝ} (c1 : 1 ≤ C) (a0 : 0 ≤ A)
    (decay : ∀ q : S.carrier, A ≤ ‖coordinateToEuclidean (S.position q)‖ →
      ‖coordinateToEuclidean (S.position q)‖*surfaceCurvatureScale S.position q ≤ C) :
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
    (_clear : 2*(A+‖coordinateToEuclidean (S.position y)‖) ≤ Real.exp x_0 ∨
      A+3*Real.exp x_right ≤ ‖coordinateToEuclidean (S.position y)‖)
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
  obtain ⟨Cb,cb,graphs⟩ := quadratic_curvature_decay_and_one_ordered_initial_multigraph_on_the_original_surface_force_arbitrarily_long_material_trapezoids S c1 a0 decay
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
  · intro z hz lo hi
    have sq := pstar_sc_norm_lg ortho (graph z hz)
    have rho := Real.exp_pos z.re
    have low : Real.exp z.re≤dist (coordinateToEuclidean (S.position (ψ z))) (coordinateToEuclidean (S.position y)) := (sq_le_sq₀ rho.le dist_nonneg).mp (by linarith only [sq,sq_nonneg (u z)])
    rcases clear with hc|hc
    · have tri := dist_triangle (coordinateToEuclidean (S.position (ψ z))) 0 (coordinateToEuclidean (S.position y))
      rw [dist_zero_right,dist_zero_left] at tri
      linarith only [tri,low,hc,Real.exp_le_exp.mpr lo]
    · have sr : 100*s≤Real.exp z.re := by rw [←Real.exp_log (show 0<100*s by positivity)];exact Real.exp_le_exp.mpr (xlo.trans lo)
      have ub : |u z|≤Real.exp z.re := by nlinarith only [height z hz,sr,mul_le_mul_of_nonneg_right eps rho.le,rho]
      have upper : dist (coordinateToEuclidean (S.position (ψ z))) (coordinateToEuclidean (S.position y)) ≤ 2*Real.exp z.re := (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [sq, sq_abs (u z),pow_le_pow_left₀ (abs_nonneg _) ub 2,sq_nonneg (Real.exp z.re)])
      have tri := dist_triangle (coordinateToEuclidean (S.position y)) (coordinateToEuclidean (S.position (ψ z))) 0
      rw [dist_zero_right,dist_zero_right,dist_comm (coordinateToEuclidean (S.position y))] at tri
      linarith only [tri,upper,hc,Real.exp_le_exp.mpr hi,rho]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_sufficiently_flat_ordered_multigraph_on_an_end_with_quadratic_curvature_decay_extends_across_every_material_logarithmic_trapezoid
