import TwoAxisHelicoid.PaperOneChosenConnectedComponentOfACapFreeExteriorPhysicalBallCarriesItsOwnActualLargeNormalizedGaussDisk
import TwoAxisHelicoid.PaperNormalizedGaussCurvatureRatio
import TwoAxisHelicoid.HolomorphicDerivativeNoncollapse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Omission of one north normal cap throughout a physical ball lying
past the compact core controls the actual curvature at its center. -/
theorem omission_of_a_north_normal_cap_on_just_the_seed_component_of_an_exterior_ball_controls_its_actual_central_curvature
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (c:ℝ) (cp:c<1):
    ∃ A B:ℝ,0≤A ∧ 0<B ∧ ∀(p:s.carrier)(r:ℝ),0<r → A+r<‖coordinateToEuclidean (s.position p)‖ →
    (∀q∈connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball (coordinateToEuclidean (s.position p)) r) p,
        (N (coordinateToEuclidean (s.position q))) 2≤c) →
    r*surfaceCurvatureScale s.position p≤B:=by
  let emb:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have fj(x:M):s.position (j.symm x)=WithLp.ofLp (x:E3):=congrArg WithLp.ofLp (congrArg Subtype.val (j.apply_symm_apply x))
  obtain ⟨K,compact,disks⟩:=one_component_of_an_exterior_original_physical_ball_omitting_a_north_normal_cap_has_a_genuine_comparable_gauss_disk ⟨s,hs⟩ normal hS
  obtain ⟨A,bound⟩:=(compact.image (continuous_subtype_val.norm:Continuous (fun q:M=>‖(q:E3)‖))).bddAbove
  let C:ℝ:=2*((1-c)⁻¹+1)
  let L:ℝ:=1+2/(1-c)
  have poss:0<1-c:=sub_pos.mpr cp
  have Cpos:0<C:=by dsimp [C];positivity
  have Lpos:0<L:=by dsimp [L];positivity
  refine ⟨max A 0,8*L*C,le_max_right _ _,by positivity,?_⟩
  intro p r rp outside cap
  let R:=r/C
  have rR:0<R:=div_pos rp Cpos
  have scale:C*R=r:=by dsimp [R];field_simp
  have away(q:M)(h:dist (q:E3) (j p:E3)≤2*((1-c)⁻¹+1)*R):q∉K:=by
    change dist (q:E3) (coordinateToEuclidean (s.position p))≤C*R at h
    rw [scale] at h
    intro inside
    have small:‖(q:E3)‖≤A:=bound (mem_image_of_mem _ inside)
    have tri:=dist_triangle (coordinateToEuclidean (s.position p)) (q:E3) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (coordinateToEuclidean (s.position p))] at tri
    linarith only [le_max_left A 0,small,h,tri,outside]
  let region:=(Subtype.val:M→E3) ⁻¹' ball (j p:E3) (C*R)
  let W:=(coordinateToEuclidean ∘ s.position) ⁻¹' ball (coordinateToEuclidean (s.position p)) r
  have capOn(q:M)(h:q∈connectedComponentIn region (j p)):(N (q:E3)) 2≤c:=by
    have base:j p∈region:=mem_ball_self (mul_pos Cpos rR)
    have sub:j.symm '' region⊆W:=by
      rintro _ ⟨u,hu,rfl⟩
      have actual:coordinateToEuclidean (s.position (j.symm u))=(u:E3):=congrArg coordinateToEuclidean (fj u)
      change dist (coordinateToEuclidean (s.position (j.symm u))) (j p:E3)<r
      rw [actual,←scale]
      exact mem_ball.mp hu
    have trans:=j.symm.continuous.continuousOn.mapsTo_connectedComponentIn base h
    have member:=connectedComponentIn_mono (j.symm (j p)) sub trans
    rw [j.symm_apply_apply] at member
    have eq:coordinateToEuclidean (s.position (j.symm q))=(q:E3):=congrArg coordinateToEuclidean (fj q)
    exact eq ▸ cap (j.symm q) member
  obtain ⟨b,F,center,cf,an,chart⟩:=disks (j p) c R cp rR away capOn
  let g:=fun z=>stereoGauss (N (F z:E3))
  have gbd(z:ℂ)(hz:z∈ball b R):‖g z‖≤L:=by
    let m:=N (F z:E3)
    have low:m 2≤c:=(chart z hz).1
    have ml:m 2<1:=low.trans_lt cp
    have ne:m≠e3:=by intro e;rw [e] at ml;norm_num [e3,coordinateToEuclidean] at ml
    have eq:‖g z‖^2=(1+m 2)/(1-m 2):=stereoGauss_norm_sq (normal.unit _ (F z).property) ne
    have db:(1+m 2)/(1-m 2)≤2/(1-c):=by
      apply (div_le_div_iff₀ (sub_pos.mpr ml) poss).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr ml.le) poss.le,low]
    dsimp [L]
    nlinarith only [eq,db,sq_nonneg (‖g z‖-1/2)]
  have smaller:closedBall b (R/2)⊆ball b R:=closedBall_subset_ball (by linarith)
  have dc:DiffContOnCl ℂ g (ball b (R/2)):=by
    refine ⟨fun z hz=>(an z (smaller (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt,?_⟩
    rw [closure_ball b (half_pos rR).ne'];exact an.continuousOn.mono smaller
  have est:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos rR) dc (fun z hz=>gbd z (smaller (sphere_subset_closedBall hz)))
  have der(z:ℂ)(hz:z∈ball b R):HasFDerivAt (fun w=>(1:ℝ) • (s.position ((j.symm ∘ F) w)-0))
      (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
    simpa only [Function.comp_apply,one_smul,sub_zero,fj] using (chart z hz).2
  have eq:=normalized_gauss_chart_physical_curvature s.regular_charts s.minimal zero_lt_one (0:Fin 3→ℝ) isOpen_ball
    (j.symm.continuous.comp_continuousOn cf) an der (mem_ball_self rR (x:=b))
  change (surfaceCurvatureScale s.position (j.symm (F b))/1)*(1+normSq (g b))^2=4*‖deriv g b‖ at eq
  rw [center,j.symm_apply_apply,div_one] at eq
  have kk:surfaceCurvatureScale s.position p≤4*‖deriv g b‖:=by
    rw [←eq]
    exact le_mul_of_one_le_right (surfaceCurvatureScale_nonnegative _ _) (one_le_pow₀ (by linarith [normSq_nonneg (g b)]) )
  have small:R*‖deriv g b‖≤2*L:=by
    have h:‖deriv g b‖*(R/2)≤L:=(le_div_iff₀ (half_pos rR)).mp est
    linarith
  calc r*surfaceCurvatureScale s.position p=(C*R)*surfaceCurvatureScale s.position p:=by rw [scale]
       _ ≤ (C*R)*(4*‖deriv g b‖):=mul_le_mul_of_nonneg_left kk (mul_nonneg Cpos.le rR.le)
       _ ≤ 8*L*C:=by nlinarith only [mul_le_mul_of_nonneg_left small Cpos.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.omission_of_a_north_normal_cap_on_just_the_seed_component_of_an_exterior_ball_controls_its_actual_central_curvature
