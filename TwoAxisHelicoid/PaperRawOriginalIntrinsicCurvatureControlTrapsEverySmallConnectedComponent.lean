import TwoAxisHelicoid.PaperCompactImmersedGaussCoordinate
import TwoAxisHelicoid.PaperPhysicalDiskComponentPaths
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.PaperDyadicPhysicalPathConcatenation
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
import TwoAxisHelicoid.PaperRawThirdAxisCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On a genuine original surface, curvature control on paths of length
at most twice the indicated radius traps the entire connected extrinsic
subball in a uniform sheet with quantitative short paths. -/
theorem original_intrinsic_curvature_control_traps_a_uniform_small_physical_component :
    ∃δ:ℝ,0<δ ∧ δ<1/4096 ∧ ∀ (s:PaperSurface)(p:s.carrier)(a R:ℝ),0<a → 0<R → 1≤a*R →
    let X:=coordinateToEuclidean ∘ s.position
    (∀q:s.carrier,HasShortPhysicalPath X p q (2*R) → surfaceCurvatureScale s.position q≤2*a) →
    ∀q∈connectedComponentIn (X ⁻¹' ball (X p) (a⁻¹/4*δ)) p,
      HasShortPhysicalPath X p q (80*dist (X q) (X p)) ∧ surfaceCurvatureScale s.position q≤2*a:=by
  obtain ⟨δ,dp,ds,bilip⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  refine ⟨δ,dp,ds,?_⟩
  intro s p a R ap rp large X bounded
  let _:LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  let _:SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _:PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  have smooth:=s.physical_position_smooth_immersion.1
  have isom(q:s.carrier)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q w)=g.inner q v w:=rfl
  have pr:IsProperMap X:=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap
  have compact:IsCompact {q:s.carrier|riemannianEDistOf g p q≤ENNReal.ofReal (2*R)}:=by
    apply (pr.isCompact_preimage (isCompact_closedBall (X p) (2*R))).of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
    intro q close
    have h:=(isometric_immersion_edist_le_pullback g smooth (fun q v=>isom q v v) p q).trans close
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact mem_closedBall.mpr ((dist_comm _ _).trans_le h)
  have intrinsic(q:s.carrier)(close:riemannianEDistOf g p q≤ENNReal.ofReal R):surfaceCurvatureScale s.position q≤2*a:=
    bounded q (has_short_physical_path_of_intrinsic_distance g X smooth (fun q v=>isom q v v) p q (by positivity)
      (close.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))))
  obtain ⟨F,G,f0,loc,an,data⟩:=immersed_gauss_coordinate_of_compact_ball_and_curvature g s.position s.smooth isom s.regular_charts s.minimal
    (minimal_nonpos_curv_sectional g s.smooth isom s.regular_charts s.minimal) p ap rp large compact intrinsic
  let Y:=fun z:ℂ=>X (F z)
  have deriv(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):HasFDerivAt Y (a⁻¹ • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (G z) 1))) z:=by
    have jet:=((coordinateToEuclidean.hasFDerivAt.comp z (data z hz).2).const_smul a⁻¹).add_const (X p)
    convert jet using 1
    funext t
    change coordinateToEuclidean (s.position (F t))=a⁻¹ • coordinateToEuclidean (a • (s.position (F t)-s.position p))+X p
    simp only [X,Function.comp_apply,map_smul,map_sub,inv_smul_smul₀ ap.ne',sub_add_cancel]
  have ce:closedBall (0:ℂ) δ⊆ball 0 (1/4096):=closedBall_subset_ball ds
  have ld:IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (1/4096)):=fun z=>loc z z.property
  have op:IsOpen (F '' ball (0:ℂ) δ):=by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z,hz,rfl⟩
    rw [←ld.isLocalHomeomorphOn.map_nhds_eq (ball_subset_ball ds.le hz)]
    exact Filter.mem_map_iff_exists_image.mpr ⟨ball 0 δ,isOpen_ball.mem_nhds hz,subset_rfl⟩
  have cf:ContinuousOn F (closedBall (0:ℂ) δ):=fun z hz=>(loc z (ce hz)).contMDiffAt.continuousAt.continuousWithinAt
  have bi:=bilip G Y a⁻¹ (inv_pos.mpr ap) an (fun z hz=>(data z hz).1) deriv
  have trap:=physical_patch_traps_component_with_short_chords X F dp (div_pos (inv_pos.mpr ap) (by norm_num)) (mul_pos (by norm_num:(0:ℝ)<20) (inv_pos.mpr ap)) f0 cf op bi
  intro q hq
  have path:=trap q hq
  have eq:(20*a⁻¹)/(a⁻¹/4)=80:=by field_simp;norm_num
  rw [eq] at path
  refine ⟨path,bounded q (path.mono ?_)⟩
  have close:dist (X q) (X p)<a⁻¹/4*δ:=connectedComponentIn_subset (X ⁻¹' ball (X p) (a⁻¹/4*δ)) p hq
  have bound:a⁻¹≤R:=by rw [inv_eq_one_div,div_le_iff₀ ap];linarith only [large,mul_comm a R]
  nlinarith [mul_lt_mul_of_pos_left ds (inv_pos.mpr ap),inv_pos.mpr ap]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_intrinsic_curvature_control_traps_a_uniform_small_physical_component
