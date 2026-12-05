import TwoAxisHelicoid.PaperAnOmittedNorthNormalCapOnAGenuinelyShortPathBallGivesANormalizedGaussDiskAtItsOriginalPhysicalCenter
import TwoAxisHelicoid.PaperNormalizedGaussCurvatureRatio
import TwoAxisHelicoid.HolomorphicDerivativeNoncollapse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Omission of one north normal cap throughout a physical ball lying
past the compact core controls the actual curvature at its center. -/
theorem omission_of_one_north_normal_cap_along_all_short_actual_material_paths_bounds_the_curvature_at_their_common_seed
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (c₀:ℝ) (cp₀:c₀<1):
    ∃ A B:ℝ,0≤A ∧ 0<B ∧ ∀(p:s.carrier)(r:ℝ),0<r → A+r<‖coordinateToEuclidean (s.position p)‖ →
    (∀q:s.carrier,HasShortPhysicalPath (coordinateToEuclidean ∘ s.position) p q r →
        (N (coordinateToEuclidean (s.position q))) 2≤c₀) →
    r*surfaceCurvatureScale s.position p≤B:=by
  let emb:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have fj(x:M):s.position (j.symm x)=WithLp.ofLp (x:E3):=congrArg WithLp.ofLp (congrArg Subtype.val (j.apply_symm_apply x))
  obtain ⟨K,compact,disks⟩:=a_single_normal_cap_omitted_along_all_short_material_paths_produces_a_comparable_gauss_disk_at_the_seed ⟨s,hs⟩ normal hS
  obtain ⟨A,bound⟩:=(compact.image (continuous_subtype_val.norm:Continuous (fun q:M=>‖(q:E3)‖))).bddAbove
  let c:ℝ:=(1+c₀)/2
  have cp:c<1:=by dsimp [c];linarith
  have margin:c₀<c:=by dsimp [c];linarith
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
  have capOn(q:M)(short:HasShortPhysicalPath (Subtype.val:M→E3) (j p) q (((1-c)⁻¹+1)*R)):(N (q:E3)) 2≤c₀:=by
    have rad:((1-c)⁻¹+1)*R≤r:=by
      have a:0≤(1-c)⁻¹+1:=by positivity
      change 2*((1-c)⁻¹+1)*R=r at scale
      nlinarith only [scale,mul_nonneg a rR.le]
    obtain ⟨γ,k,kb,lip⟩:=short
    let η:=γ.map j.symm.continuous
    have trans:HasShortPhysicalPath (coordinateToEuclidean ∘ s.position) (j.symm (j p)) (j.symm q) r:=by
      refine ⟨η,k,kb.trans rad,LipschitzWith.of_dist_le_mul ?_⟩
      intro y z
      change dist (coordinateToEuclidean (s.position (j.symm (γ y)))) (coordinateToEuclidean (s.position (j.symm (γ z))))≤_
      rw [fj,fj]
      exact lip.dist_le_mul y z
    rw [j.symm_apply_apply] at trans
    have eq:coordinateToEuclidean (s.position (j.symm q))=(q:E3):=congrArg coordinateToEuclidean (fj q)
    exact eq ▸ cap (j.symm q) trans
  obtain ⟨b,F,center,cf,an,chart⟩:=disks (j p) c₀ c R margin cp rR away capOn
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
#print axioms TwoAxisHelicoid.Paper.omission_of_one_north_normal_cap_along_all_short_actual_material_paths_bounds_the_curvature_at_their_common_seed
