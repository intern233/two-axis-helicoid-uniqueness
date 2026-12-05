import TwoAxisHelicoid.PaperTheTruePhysicalHeightOfTheFixedFrameOriginalMaterialRectangleHasOneCanonicalPositiveAngleLogarithmicParameterOnItsWholeClosedWindow
import TwoAxisHelicoid.PaperEveryGenuineContinuousLogarithmicLiftOfTheOriginalDilatedSurfaceWithNearlyPolarNormalsHasTrueAnalyticCartesianMinimalChartsWithUniformSlopeAndExactNormalRecovery
import TwoAxisHelicoid.PaperEveryConvexLogarithmicWindowOfOverlappingTrueSmallSlopeCartesianMinimalGraphsHasOneDominantHorizontalCoordinateAndOneConsistentlyOrientedHolomorphicGaussMap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff

/-- The fixed-frame angle is measured in positive radians.  Both sheets are
restrictions of one global dominant coordinate on the unwrapped rectangle. -/
theorem every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a R B ε:ℝ}(ap:0<a)(rp:1≤R)(bp:0≤B)(ep:0≤ε)(small:ε≤1/16)
    {m:E3}(unit:‖m‖=1)(F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))
    (project:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),
      concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (F (r,t))))=r.val • orientationRay (t.val:OrientationCircle))
    (tilt:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),let n:=N (coordinateToEuclidean (s.position (F (r,t))));‖n-m‖≤2*ε ∨ ‖n+m‖≤2*ε)
    (z₀ w₀:ℂ):
    let Ω:=originalFixedFrameLogDomain R B
    let h:=originalFixedFrameLogHeight s F a m
    let p:=materialCartesianSlopeOfLogHeight h 1
    ∃W:ℂ→ℂ,W z₀=w₀ ∧ ∀z∈Ω,
      AnalyticAt ℝ h z ∧ SublinearSepLogMinimal h z ∧
      sublinearSepGradSq h z/(Real.exp z.re)^2≤(4*ε)^2 ∧ ‖p z‖≤4*ε ∧
      (∀hz:originalFixedFrameClosedLogParameters R B z,
        let n:=N (coordinateToEuclidean (s.position (F (⟨Real.exp z.re,hz.1⟩,⟨z.im/(2*Real.pi),hz.2⟩))))
        concentrationPlaneProjection unit n= -(inner ℝ n m) • p z) ∧
      ContDiffAt ℝ ∞ W z ∧ HasFDerivAt W ((dominantHorizontalGraphForm (p z)).comp (fderiv ℝ exp z)) z ∧
      ∃G:ℂ→ℂ,AnalyticAt ℂ G (W z) ∧ (upwardDominantGauss ∘ p)=ᶠ[𝓝 z] G ∘ W:=by
  intro Ω h p
  obtain ⟨op,conv⟩:=originalFixedFrameLogDomain_open_convex R B
  obtain ⟨f,cont,record⟩:=originalFixedFrameLogHeight_is_the_height_of_a_continuous_actual_material_lift s rp bp unit F project
  let X:=fun q:s.carrier=>coordinateToEuclidean (s.position q)
  let h₁:=fun w=>inner ℝ (a • X (f w)) m
  have hh:EqOn h h₁ Ω:=by intro z hz;obtain ⟨_,_,_,val⟩:=record z hz;exact val
  have pr(z:ℂ)(hz:z∈Ω):concentrationPlaneProjection unit (a • X (f z))=exp z:=by obtain ⟨_,_,val,_⟩:=record z hz;exact val
  have pole (z:ℂ)(hz:z∈Ω):‖N (X (f z))-m‖≤2*ε ∨ ‖N (X (f z))+m‖≤2*ε:=by
    obtain ⟨closed,eq,_,_⟩:=record z hz
    rw [eq];exact tilt _ _
  have raw:=every_true_continuous_material_logarithmic_section_of_the_original_dilated_surface_has_actual_cartesian_minimal_graph_germs_with_uniform_slope_and_true_normal_recovery
    s normal ap unit op cont pr (by positivity:0≤2*ε) (by linarith) pole
  have charts(z:ℂ)(hz:z∈Ω): ∃u:ℂ→ℝ,(h=ᶠ[𝓝 z] u ∘ exp) ∧
      (p=ᶠ[𝓝 z] utsMgGrad u ∘ exp) ∧
      (∀ᶠ y in 𝓝 (exp z),AnalyticAt ℝ u y ∧ MinimalGraphEquation u y ∧ ‖utsMgGrad u y‖≤4*ε) ∧
      concentrationPlaneProjection unit (N (X (f z)))= -(inner ℝ (N (X (f z))) m) • p z:=by
    obtain ⟨u,law,geom,norm⟩:=raw z hz
    have both:h=ᶠ[𝓝 z] u ∘ exp:=(hh.eventuallyEq_of_mem (op.mem_nhds hz)).trans law
    have slopes:p=ᶠ[𝓝 z] utsMgGrad u ∘ exp:=by
      filter_upwards [both.eventually_nhds] with v atv
      exact the_cartesian_slope_of_an_actual_log_height_equals_the_gradient_of_each_local_cartesian_height_through_the_exponential atv
    refine ⟨u,both,slopes,?_,?_⟩
    · filter_upwards [geom] with y yy
      exact ⟨yy.1,yy.2.1,by linarith [yy.2.2]⟩
    · rw [slopes.self_of_nhds];exact norm
  obtain ⟨V,global⟩:=a_convex_window_of_actual_small_slope_cartesian_minimal_graphs_has_a_global_dominant_coordinate_with_the_true_finite_gauss_holomorphic_in_that_same_coordinate
    (π:=exp) (p:=p) op conv (fun z _=>(analyticAt_cexp (z:=z)).restrictScalars.contDiffAt) (by
      intro z hz
      obtain ⟨u,_,slope,geom,_⟩:=charts z hz
      refine ⟨u,slope,?_⟩
      filter_upwards [geom] with y yy
      exact ⟨yy.1.contDiffAt,yy.2.1,yy.2.2.trans (by linarith)⟩)
  let c:=w₀-V z₀
  let W:=fun z=>V z+c
  refine ⟨W,by dsimp [W,c];abel,?_⟩
  intro z hz
  obtain ⟨u,equal,slopes,near,norm⟩:=charts z hz
  obtain ⟨smooth,minimal,size⟩:=near.self_of_nhds
  obtain ⟨ah,logmin⟩:=the_true_logarithmic_minimal_graph_equation_and_analytic_regularity_hold_for_each_exponential_pullback_of_a_classical_analytic_cartesian_minimal_sheet equal smooth minimal
  have bound:‖p z‖≤4*ε:=slopes.self_of_nhds ▸ size
  have sq:=the_actual_material_cartesian_height_slope_has_squared_norm_equal_to_the_normalized_log_height_gradient_squared_divided_by_the_squared_exponential_radius (R:=1) (by norm_num) z ah.differentiableAt
  have law:sublinearSepGradSq h z/(Real.exp z.re)^2≤(4*ε)^2:=by
    simp only [div_one] at sq
    rw [←sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bound
  obtain ⟨sw,dw,G,ag,gg⟩:=global z hz
  refine ⟨ah,logmin,law,bound,?_,sw.add contDiffAt_const,dw.add_const c,fun x=>G (x-c),?_,?_⟩
  · intro hc
    obtain ⟨_,eq,_,_⟩:=record z hz
    rwa [eq] at norm
  · have az:AnalyticAt ℂ G (W z-c):=by simpa [W] using ag
    exact AnalyticAt.comp (f:=fun x:ℂ=>x-c) (x:=W z) az (analyticAt_id.sub analyticAt_const)
  · filter_upwards [gg] with v hv
    change upwardDominantGauss (p v)=G ((V v+c)-c)
    rw [add_sub_cancel_right];exact hv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field
