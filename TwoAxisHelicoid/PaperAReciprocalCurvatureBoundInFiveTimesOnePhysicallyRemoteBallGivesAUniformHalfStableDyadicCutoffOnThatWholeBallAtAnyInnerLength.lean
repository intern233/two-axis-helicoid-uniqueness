import TwoAxisHelicoid.PaperQuadraticCurvatureDecayOnAnActualOriginalEndForcesAUniformHalfStableCutoffWithQuadraticBadAreaAndLogarithmicEnergyOnEveryTruncatedExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle Complex MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A moving original ball uses only the curvature within five times its physical
radius. The innermost dyadic scale is arbitrary and the cutoff includes the center. -/
theorem quadratic_curvature_control_inside_five_times_one_remote_original_ball_gives_a_half_stable_cutoff_on_the_whole_ball_at_any_inner_length
    (s:PaperSurface) :
    let X:=coordinateToEuclidean ∘ s.position
    letI:=s.physical_sigmaCompactSpace
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃A>0,∀{H δ t:ℝ},1≤H→0<δ→16*δ≤t→∀o:s.carrier,A+3*t≤‖X o‖ →
      (∀x:s.carrier,dist (X x) (X o)≤5*t→(dist (X x) (X o)+δ)*surfaceCurvatureScale s.position x≤2*H) →
      let T:Set s.carrier:={q|dist (X q) (X o)<t}
      ∃(ψ:s.carrier→ℝ)(Ω:Set s.carrier),ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ ∧
        (∀q,0≤ψ q ∧ ψ q≤1) ∧ IsOpen Ω ∧ Ω⊆T ∧ T∩tsupport ψ⊆Ω ∧
        μ {q∈T|ψ q<1}≤ENNReal.ofReal (pstarLemmaDAreaConst H 0*t^2) ∧
        (∫⁻ q in {q∈T|ψ q<1},ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ)≤
          ENNReal.ofReal (pstarLemmaDCurvSlope H 0*Real.log (t/δ)+pstarLemmaDCurvConst H 0) ∧
        Integrable (normGradSqFun (I:=𝓘(ℝ,ℂ)) g ψ) μ ∧
        (∫q,normGradSqFun (I:=𝓘(ℝ,ℂ)) g ψ q ∂μ)≤pstarLemmaDEnergySlope H 0*Real.log (t/δ)+pstarLemmaDEnergyConst H 0 ∧
        ∀f:s.carrier→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f→HasCompactSupport f→tsupport f⊆Ω→
          0 ≤ intrinsicJacobiEnergy g (fun q=> -surfaceGaussianCurvature g q) f:=by
  classical
  intro X
  let _:=s.physical_sigmaCompactSpace
  intro g μ
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨D,Y,N,c,cp,_,cn,unit,orth,onY,an,conf,rank,inj,align,cover⟩:=every_original_surface_has_one_oriented_conformal_annular_parameter_covering_its_whole_true_exterior s
  obtain ⟨b,bp,disks⟩:=every_original_intrinsic_ball_smaller_than_the_physical_distance_from_the_genus_core_lies_in_its_own_planar_material_component s
  refine ⟨b+c,add_pos bp cp,?_⟩
  intro H δ t h1 dp large o far control T
  have tp:0<t:=by linarith only [large,dp]
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let K:=X ⁻¹' closedBall (X o) t
  have geom(q:s.carrier):‖X o‖≤dist (X q) (X o)+‖X q‖:=by simpa only [dist_zero_right,dist_comm (X o) (X q)] using dist_triangle (X o) (X q) 0
  have sub(q:s.carrier)(hq:q∈T):q∈K:=mem_closedBall.mpr (show dist (X q) (X o)<t from hq).le
  have chart(q:s.carrier)(hq:q∈T):c≤‖X q‖:=by
    change dist (X q) (X o)<t at hq
    linarith only [geom q,far,hq,tp,bp]
  have hdisk(k:Fin (pstarShellCount δ t+1))(q:s.carrier)(hq:q∈materialFirstHitBand s.position o T δ k.1):
      ∃V:Set s.carrier,IsOpen V ∧ Nonempty (V≃ₜℂ) ∧ {x|riemannianEDistOf g q x<ENNReal.ofReal (4*(8*pstarBandRho H δ k.1))}⊆V:=by
    have pr:=pstarBandRho_pos (zero_lt_one.trans_le h1) dp k.1
    have coeff:(5/10000000000:ℝ)/(32*H)≤1/512:=(div_le_iff₀ (by linarith : 0<32*H)).mpr (by linarith)
    have shr:4*(8*pstarBandRho H δ k.1)≤pstarBandR δ k.1/16:=by
      rw [pstarBandRho_eq]
      nlinarith only [mul_le_mul_of_nonneg_right coeff (pstarBandR_pos dp k.1).le]
    have distq:dist (X q) (X o)<t:=hq.1
    have bound:pstarBandR δ k.1≤t:=by
      rcases hq.2.1 with zero|radius
      · simpa [zero,pstarBandR] using large
      · exact radius.trans distq.le
    have good:b+4*(8*pstarBandRho H δ k.1)≤‖X q‖:=by linarith only [shr,bound,distq,far,geom q,cp,tp]
    exact ⟨_,disks q _ (by positivity) good⟩
  have near (m x:s.carrier){u:ℝ}(pos:0≤u)(hit:riemannianEDistOf g m x≤ENNReal.ofReal u):dist (X x) (X m)≤u:=
    (dist_comm _ _).trans_le (ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) pos hit)
  have bound:=arbitrary_genus_dyadic_region_in_one_oriented_conformal_window_has_a_half_stable_cutoff_with_quadratic_bad_area_and_log_energy
    g s.closedEmbedding.isEmbedding s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal cn unit orth o
    (s:=δ) (t:=t) (C₁bar:=H) (N_cov:=0) (S_cl:=univ) (S_int:=univ) (K_edge:=∅) (T_open:=T) (K_comp:=K)
    dp large h1 (isOpen_lt (emb.continuous.dist continuous_const) continuous_const)
    isOpen_univ Subset.rfl (subset_univ _) (fun q hq=>sub q hq) (emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    D onY an conf rank inj align (fun q hq=>cover q (chart q hq)) hdisk
    (fun q hq=>(show dist (X q) (X o)<t from hq).le) (fun q _=>all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s q (by linarith : 0≤4*t))
    (fun q _ _=>⟨s.closedEmbedding.isClosed_range.inter isClosed_closedBall,by rw [image_univ];exact (isCompact_closedBall _ _).inter_left s.closedEmbedding.isClosed_range⟩)
    (fun m hm x hx=>⟨mem_univ _,control x (by
      have dm:dist (X m) (X o)<t:=hm
      have rad:max (δ/2) (dist (X m) (X o)/4)≤t:=max_le (by linarith only [large,dp]) (by linarith only [dm,tp])
      have d:=near m x (le_max_of_le_left (by positivity)) hx
      have sm:dist (X x) (X m)≤t:=d.trans rad
      linarith only [dist_triangle (X x) (X m) (X o),sm,dm,tp])⟩)
    (fun m _ hm=>⟨mem_univ _,fun x hx=>⟨mem_univ _,control x (by
      change dist (X m) (X o)≤4*t at hm
      have rad:max (δ/10) (dist (X m) (X o)/10)≤t:=max_le (by linarith only [large,dp]) (by linarith only [hm,tp])
      have d:=near m x (le_max_of_le_left (by positivity)) hx
      have sm:dist (X x) (X m)≤t:=d.trans rad
      linarith only [dist_triangle (X x) (X m) (X o),sm,hm])⟩⟩)
    (fun _ _ x _=>notMem_empty (x:=x))
    (fun _=>⟨Fin.elim0,Fin.elim0,(fun j=>Fin.elim0 j),(fun j=>Fin.elim0 j),fun _ impossible=>False.elim impossible,(fun j=>Fin.elim0 j)⟩)
  exact bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_control_inside_five_times_one_remote_original_ball_gives_a_half_stable_cutoff_on_the_whole_ball_at_any_inner_length
