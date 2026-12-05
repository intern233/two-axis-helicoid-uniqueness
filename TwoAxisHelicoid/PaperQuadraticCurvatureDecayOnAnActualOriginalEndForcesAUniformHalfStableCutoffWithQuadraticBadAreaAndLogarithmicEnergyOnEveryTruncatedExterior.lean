import TwoAxisHelicoid.PaperAQuadraticallyControlledDyadicRegionOfAnyGenusInOneTrueConformalWindowHasAHalfStableCutoffWithQuadraticBadAreaAndLogEnergy
import TwoAxisHelicoid.PaperAllFarIntrinsicBallsOfUpToTheDistanceFromTheGenusCoreLieInsideSingleTrueMaterialPlanarPatches
import TwoAxisHelicoid.PaperTheTrueOriginalPuncturedTorusHasOneCofinalOrientedAnalyticConformalAnnularWindowForEveryDyadicTest
import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle Complex MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A decay bound outside one compact set gives the regularized bound
at every original point about any fixed material center. -/
theorem original_quadratic_curvature_decay_gives_a_whole_regularized_curvature_bound_about_each_material_center
    (s:PaperSurface)(o:s.carrier){C R:ℝ}
    (decay:∀q:s.carrier,R≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    let X:=coordinateToEuclidean ∘ s.position
    ∃H:ℝ,1≤H ∧ ∀q,(dist (X q) (X o)+1)*surfaceCurvatureScale s.position q≤2*H:=by
  intro X
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let d:=max R (‖X o‖+1)
  let F:=fun q=>(dist (X q) (X o)+1)*surfaceCurvatureScale s.position q
  have cc:Continuous F:=((emb.continuous.dist continuous_const).add continuous_const).mul (surfaceCurvatureScale_continuous s.regular_charts s.minimal)
  obtain ⟨b,bp,bd⟩:=(((emb.isProperMap.isCompact_preimage (isCompact_closedBall 0 d)).image cc).isBounded).exists_pos_norm_le
  let H:=max 1 (max b C)
  have bl:b≤H:=(le_max_left b C).trans (le_max_right _ _)
  have cl:C≤H:=(le_max_right b C).trans (le_max_right _ _)
  refine ⟨H,le_max_left _ _,fun q=>?_⟩
  by_cases low:‖X q‖≤d
  · have val:=bd _ (mem_image_of_mem F (show q∈X ⁻¹' closedBall 0 d from mem_closedBall_zero_iff.mpr low))
    change F q≤2*H
    change |F q|≤b at val
    linarith only [val,le_abs_self (F q),bl,bp]
  · have high:d<‖X q‖:=lt_of_not_ge low
    have val:=decay q ((le_max_left _ _).trans high.le)
    have tri:=dist_triangle (X q) 0 (X o)
    rw [dist_zero_right,dist_zero_left] at tri
    have mult:=mul_le_mul_of_nonneg_right (show dist (X q) (X o)+1≤2*‖X q‖ by linarith only [tri,high,le_max_right R (‖X o‖+1)]) (surfaceCurvatureScale_nonnegative s.position q)
    change ‖X q‖*surfaceCurvatureScale s.position q≤C at val
    nlinarith only [mult,val,cl]

/-- An original unmarked punctured torus with quadratic curvature decay has,
on every truncation of one fixed physical exterior, a single globally defined
half-stability cutoff. The bad set has quadratic area, its curvature and the
total Dirichlet cost of the cutoff grow at most logarithmically. -/
theorem quadratic_curvature_decay_on_the_original_surface_gives_half_stable_cutoffs_on_all_truncated_exteriors_with_uniform_area_curvature_and_dirichlet_bounds
    (s:PaperSurface)(o:s.carrier){C R:ℝ}
    (decay:∀q:s.carrier,R≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    let X:=coordinateToEuclidean ∘ s.position
    letI:=s.physical_sigmaCompactSpace
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃H:ℝ,1≤H ∧ ∃B>0,∀t:ℝ,16≤t→
      let T:Set s.carrier:={q|B<dist (X q) (X o) ∧ dist (X q) (X o)<t}
      ∃(ψ:s.carrier→ℝ)(Ω:Set s.carrier),ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ ∧
        (∀q,0≤ψ q ∧ ψ q≤1) ∧ IsOpen Ω ∧ Ω⊆T ∧ T∩tsupport ψ⊆Ω ∧
        μ {q∈T|ψ q<1}≤ENNReal.ofReal (pstarLemmaDAreaConst H 0*t^2) ∧
        (∫⁻ q in {q∈T|ψ q<1},ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ)≤
          ENNReal.ofReal (pstarLemmaDCurvSlope H 0*Real.log t+pstarLemmaDCurvConst H 0) ∧
        Integrable (normGradSqFun (I:=𝓘(ℝ,ℂ)) g ψ) μ ∧
        (∫q,normGradSqFun (I:=𝓘(ℝ,ℂ)) g ψ q ∂μ)≤pstarLemmaDEnergySlope H 0*Real.log t+pstarLemmaDEnergyConst H 0 ∧
        ∀f:s.carrier→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f→HasCompactSupport f→tsupport f⊆Ω→
          0 ≤ intrinsicJacobiEnergy g (fun q=> -surfaceGaussianCurvature g q) f:=by
  classical
  intro X
  let _:=s.physical_sigmaCompactSpace
  intro g μ
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  obtain ⟨H,h1,global⟩:=original_quadratic_curvature_decay_gives_a_whole_regularized_curvature_bound_about_each_material_center s o decay
  obtain ⟨D,Y,N,c,cp,_,cn,unit,orth,onY,an,conf,rank,inj,align,cover⟩:=every_original_surface_has_one_oriented_conformal_annular_parameter_covering_its_whole_true_exterior s
  obtain ⟨b,bp,disks⟩:=every_original_intrinsic_ball_smaller_than_the_physical_distance_from_the_genus_core_lies_in_its_own_planar_material_component s
  let B:=4*(b+c+‖X o‖+1)
  have hB:0<B:=by dsimp [B];positivity
  refine ⟨H,h1,B,hB,?_⟩
  intro t large T
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let K:=X ⁻¹' closedBall (X o) t
  have geom(q:s.carrier):dist (X q) (X o)≤‖X q‖+‖X o‖:=by simpa only [dist_zero_right,dist_zero_left] using dist_triangle (X q) 0 (X o)
  have trans(q:s.carrier)(hq:q∈T):c≤‖X q‖:=by
    have far:B<dist (X q) (X o):=hq.1
    dsimp [B] at far
    linarith only [far,geom q,bp,cp,norm_nonneg (X o)]
  have sub(q:s.carrier)(hq:q∈T):q∈K:=mem_closedBall.mpr hq.2.le
  have hdisk(k:Fin (pstarShellCount 1 t+1))(q:s.carrier)(hq:q∈materialFirstHitBand s.position o T 1 k.1):
      ∃V:Set s.carrier,IsOpen V ∧ Nonempty (V≃ₜℂ) ∧ {x|riemannianEDistOf g q x<ENNReal.ofReal (4*(8*pstarBandRho H 1 k.1))}⊆V:=by
    have pr:=pstarBandRho_pos (lt_of_lt_of_le zero_lt_one h1) zero_lt_one k.1
    have coeff:(5/10000000000:ℝ)/(32*H)≤1/512:=(div_le_iff₀ (by linarith : 0<32*H)).mpr (by linarith)
    have shr:4*(8*pstarBandRho H 1 k.1)≤pstarBandR 1 k.1/16:=by
      rw [pstarBandRho_eq]
      nlinarith only [mul_le_mul_of_nonneg_right coeff (pstarBandR_pos zero_lt_one k.1).le]
    have far:B<dist (X q) (X o):=hq.1.1
    dsimp [B] at far
    have good:b+4*(8*pstarBandRho H 1 k.1)≤‖X q‖:=by
      rcases hq.2.1 with eqn|rad
      · have scale:pstarBandR 1 k.1=16:=by rw [eqn];norm_num [pstarBandR]
        rw [scale] at shr
        linarith only [shr,far,geom q,bp,cp,norm_nonneg (X o)]
      · change pstarBandR 1 k.1≤dist (X q) (X o) at rad
        linarith only [shr,rad,far,geom q,bp,cp,norm_nonneg (X o)]
    exact ⟨_,disks q _ (by positivity) good⟩
  have bound:=arbitrary_genus_dyadic_region_in_one_oriented_conformal_window_has_a_half_stable_cutoff_with_quadratic_bad_area_and_log_energy
    g s.closedEmbedding.isEmbedding s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal cn unit orth o
    (s:=1) (t:=t) (C₁bar:=H) (N_cov:=0) (S_cl:=univ) (S_int:=univ) (K_edge:=∅) (T_open:=T) (K_comp:=K)
    zero_lt_one (by simpa only [mul_one] using large) h1
    ((isOpen_lt continuous_const (emb.continuous.dist continuous_const)).inter
      (isOpen_lt (emb.continuous.dist continuous_const) continuous_const))
    isOpen_univ Subset.rfl (subset_univ _) (fun q hq=>sub q hq) (emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    D onY an conf rank inj align (fun q hq=>cover q (trans q hq)) hdisk
    (fun q hq=>hq.2.le) (fun q _=>all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s q (by linarith : 0≤4*t))
    (fun q _ _=>⟨s.closedEmbedding.isClosed_range.inter isClosed_closedBall,by rw [image_univ];exact (isCompact_closedBall _ _).inter_left s.closedEmbedding.isClosed_range⟩)
    (fun _ _ x _=>⟨mem_univ _,global x⟩)
    (fun _ _ _=>⟨mem_univ _,fun x _=>⟨mem_univ _,global x⟩⟩)
    (fun _ _ x _=>notMem_empty (x:=x))
    (fun _=>⟨Fin.elim0,Fin.elim0,(fun j=>Fin.elim0 j),(fun j=>Fin.elim0 j),fun _ impossible=>False.elim impossible,(fun j=>Fin.elim0 j)⟩)
  simpa only [div_one,μ,g,PaperSurface.physicalRiemannianArea] using bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_quadratic_curvature_decay_gives_a_whole_regularized_curvature_bound_about_each_material_center
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_on_the_original_surface_gives_half_stable_cutoffs_on_all_truncated_exteriors_with_uniform_area_curvature_and_dirichlet_bounds
