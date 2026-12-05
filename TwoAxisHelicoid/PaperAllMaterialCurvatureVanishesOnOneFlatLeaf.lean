import TwoAxisHelicoid.PaperMaterialNonflatPlaqueOnSameFilter
import TwoAxisHelicoid.PaperFlatRegularPlaneForbidsPersistentRawCurvature
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every physical sheet in a fixed neighborhood of a regular point of
a single flat leaf has arbitrarily small rescaled curvature along its
actual atlas filter. Nearby leaves may be nonflat and have any multiplicity. -/
theorem all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L)(finer:(l:Filter ℕ)≤atTop)
    (reg:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) q≤B)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {x m:E3}(xr:x∈L \ S)(unit:‖m‖=1)
    (orth:∀z∈A.leaf x,∀v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) m=0)
    {e:ℝ}(ep:0<e):
    ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,dist (a i • coordinateToEuclidean (s.position q)) x<δ →
       surfaceCurvatureScale s.position q<e*a i:=by
  apply uniform_physical_neighborhood_of_all_selected_points finer
  intro p conv
  by_contra fail
  have low:∀ᶠ i in (l:Filter ℕ),e*a i≤ surfaceCurvatureScale s.position (p i):=by
    exact (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp fail)).mono fun i hn=>le_of_not_gt hn
  obtain ⟨V,nh,B,bd⟩:=reg x xr.2
  obtain ⟨R,rp,ballV⟩:=Metric.mem_nhds_iff.mp nh
  obtain ⟨Q,g,ag,nonflat,der⟩:=material_curvature_lower_bound_produces_nonflat_plaque_along_same_filter
    s l finer a A.positive p conv R rp ballV B (finer bd) ep low outside
  let b:ℝ:=(max 1 (max B (4/R)))⁻¹
  have bp:0<b:=inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨r,rad,small,_,leaf⟩:=A.leaf_contains_patch_nbhd xr (A.mem_leaf_self x) Q
  have near:∀ᶠ z in 𝓝 (0:ℂ),∀v:ℂ,inner ℝ (coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (g z) 1) v)) m=0:=by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) rad] with z hz
    intro v
    have qleaf:=(leaf z hz).1
    have zr:=A.leaf_subset_regular xr qleaf
    have dz:=ball_subset_ball small hz
    have eq:=A.tangentPlane_eq_of_patch zr Q dz rfl
    have orth:=orth _ qleaf _ (eq ▸ (show fderiv ℝ Q.position z v∈(fderiv ℝ Q.position z).range from ⟨v,rfl⟩))
    rw [(der z dz).fderiv,_root_.smul_apply,map_smul,real_inner_smul_left] at orth
    exact (mul_eq_zero.mp orth).resolve_left bp.ne'
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have gc:=analytic_normalized_gauss_constant_of_flat_germ (by norm_num:0<(1/4096:ℝ)) ag unit near
  have germ:g=ᶠ[𝓝 (0:ℂ)] fun _=>g 0:=by
    filter_upwards [isOpen_ball.mem_nhds zero] with z hz
    exact gc hz
  exact nonflat (germ.deriv_eq.trans (deriv_const _ _))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature
