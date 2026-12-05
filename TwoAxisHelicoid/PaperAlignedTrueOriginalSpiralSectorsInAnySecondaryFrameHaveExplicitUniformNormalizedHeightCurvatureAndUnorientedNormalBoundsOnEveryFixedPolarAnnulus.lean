import TwoAxisHelicoid.PaperEveryPointOfAnAlignedOriginalAnchoredSpiralAboveItsInnerRadiusHasQuantitativeTrueHeightAndSpatialDistanceRelativeToItsOwnActualCurvatureCenter
import TwoAxisHelicoid.PaperTwoUnitVectorsWithSmallHorizontalComponentsInOneOrthogonalFrameHaveNearbyUnorientedNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Estimates on a whole material sector after a secondary dilation. The
translation of the ambient origin does not enter the bounds. -/
theorem each_original_anchored_material_spiral_in_its_actual_secondary_zoom_has_quantitative_true_height_curvature_and_normal_bounds_on_every_testing_annulus
    {s:PaperSurface}{ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){a t:ℝ}(ap:0<a)(tp:0<t)
    (o:E3){n:E3}(unit:‖n‖=1){p:s.carrier}{ℓ L σ b:ℝ}{m:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun q=>a • coordinateToEuclidean (s.position q)) (fun q=>a • s.position q) p ℓ L m σ b)
    (lp:0<ℓ)(wd:ℓ<L)(sn:0≤σ){A:ℝ}(an:0≤A)(tilt:‖graphFrameHorizontal G.T n‖≤A)
    {r R:ℝ}(rp:0<r)(lower:ℓ≤t*r)
    {u:ℂ}(um:u∈almostFlatLogRegion (ℓ/4) L G.α m)(rr:t*r≤Real.exp u.re)(rR:Real.exp u.re≤t*R):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let Z:=fun q:s.carrier=>t⁻¹ • (X q-o)
    let q:=G.Ψ u
    let nx:=ν (coordinateToEuclidean (s.position q))
    |inner ℝ (Z q-Z p) n|≤(3+σ*(2*Real.pi*(m:ℝ)))*(ℓ/t)+(A+σ)*R ∧
      t*surfaceCurvatureScale (fun q=>a • s.position q) q≤σ/r ∧
      (‖nx-n‖≤2*(σ+A) ∨ ‖nx+n‖≤2*(σ+A)) := by
  intro X Z q nx
  have rad:Real.log ℓ≤u.re:=by simpa only [Real.log_exp] using Real.log_le_log lp (lower.trans rr)
  have info:=every_point_of_an_aligned_original_anchored_spiral_has_true_height_bounded_by_its_polar_radius_times_the_total_tilt_plus_the_anchoring_error G lp wd sn unit tilt um rad
  have ht:|inner ℝ (X q-X p) n|≤Real.exp u.re*A+(3*ℓ+σ*(2*Real.pi*(m:ℝ)*ℓ+Real.exp u.re)):=info.2.2.2.2
  have shift:Z q-Z p=t⁻¹ • (X q-X p):=by dsimp only [Z];rw [←smul_sub,sub_sub_sub_cancel_right]
  refine ⟨?_,?_,?_⟩
  · rw [shift,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr tp),←div_eq_inv_mul,div_le_iff₀ tp]
    calc
      |inner ℝ (X q-X p) n| ≤ (3+σ*(2*Real.pi*(m:ℝ)))*ℓ+(A+σ)*Real.exp u.re := by linarith only [ht]
      _ ≤ (3+σ*(2*Real.pi*(m:ℝ)))*ℓ+(A+σ)*(t*R) := add_le_add le_rfl (mul_le_mul_of_nonneg_left rR (add_nonneg an sn))
      _ = _ := by field_simp
  · let k:=surfaceCurvatureScale (fun q=>a • s.position q) q
    have kn:0≤k:=surfaceCurvatureScale_nonnegative _ _
    have sq:1≤Real.sqrt 2:=by nlinarith only [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
    have cap:=G.graph.curvature u um
    change Real.sqrt 2*k*Real.exp u.re≤σ at cap
    apply (le_div_iff₀ rp).mpr
    calc
      t*k*r=k*(t*r) := by ring
      _ ≤ k*Real.exp u.re := mul_le_mul_of_nonneg_left rr kn
      _ ≤ Real.sqrt 2*k*Real.exp u.re := mul_le_mul_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right sq kn) (Real.exp_pos _).le
      _ ≤ σ := cap
  · have nunit:‖nx‖=1:=normal.unit _ ⟨G.Ψ u,rfl⟩
    have proj:‖graphFrameHorizontal G.T nx‖≤σ:=by
      apply le_of_sq_le_sq _ sn
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp only [graphFrameHorizontal,nx,q]
      simpa only [sq] using original_anchored_log_graph_normal_has_small_horizontal_part rfl normal ap G um
    exact small_horizontal_parts_of_unit_vectors_in_the_same_frame_control_their_unoriented_distance G.T G.graph.orthogonal nx n nunit unit sn an proj tilt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_original_anchored_material_spiral_in_its_actual_secondary_zoom_has_quantitative_true_height_curvature_and_normal_bounds_on_every_testing_annulus
