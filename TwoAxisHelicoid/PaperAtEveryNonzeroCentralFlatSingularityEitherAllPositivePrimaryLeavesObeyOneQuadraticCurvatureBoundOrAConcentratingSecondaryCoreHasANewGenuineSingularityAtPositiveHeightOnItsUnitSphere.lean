import TwoAxisHelicoid.PaperAnySequenceOfPossiblyDifferentRegularPrimaryLeavesAtUnitNormalizedRadiusWithDivergingScaleWeightedCurvatureAndUniformlyPositiveNormalizedHeightForcesAGenuinePositiveSecondarySingularity
import TwoAxisHelicoid.PaperTheActualPrincipalCurvatureOfEveryRegularPrimaryLeafInTheEquatorialConeAboutAnyNonzeroSingularityHasAUniformInverseDistanceBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem at_every_true_nonzero_central_flat_singularity_either_the_entire_closed_positive_side_of_the_regular_primary_atlas_has_one_inverse_distance_curvature_bound_or_a_true_intermediate_zoom_has_a_positive_unit_sphere_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 → IsFlatBlowdownPlane D.atlas n 0 →
    (∃r>0,∃C>0,∀x:E3,∀xr:x∈D.L\D.P,0≤ inner ℝ x n → dist x w<r →
      dist x w*chartCurvatureScale (D.atlas.patches x xr).position 0≤C) ∨
    (∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ ∃c v:ℕ→s.carrier,∃z:E3,
      let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
      let o:=fun i=>X i (c i)
      let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
      Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>t i*κ i (c i)) (D.l:Filter ℕ) atTop ∧
      Tendsto (fun i=>(t i)⁻¹ • (X i (v i)-o i)) (D.l:Filter ℕ) (𝓝 z) ∧
      Tendsto (fun i=>t i*κ i (v i)) (D.l:Filter ℕ) atTop ∧ ‖z‖=1 ∧ inner ℝ z n∈Icc η 1 ∧
      z∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)):=by
  classical
  obtain ⟨η,ep,wedge⟩:=in_the_equatorial_wedge_about_any_nonzero_first_merger_singularity_the_true_intrinsic_leaf_principal_curvature_times_distance_is_at_most_forty_eight D
  refine ⟨η,ep,?_⟩
  intro n w ws nz wh flat
  by_cases bounded:∃r>0,∃C>0,∀x:E3,∀xr:x∈D.L\D.P,0≤ inner ℝ x n → dist x w<r → dist x w*chartCurvatureScale (D.atlas.patches x xr).position 0≤C
  · exact Or.inl bounded
  right
  push Not at bounded
  let r:=fun j:ℕ=>min ((j:ℝ)+1)⁻¹ (‖w‖/4)
  have rp(j):0<r j:=lt_min (by positivity) (div_pos (norm_pos_iff.mpr nz) (by norm_num))
  have bad(j:ℕ):=bounded (r j) (rp j) ((j:ℝ)+49) (by positivity)
  choose x xr height small blow using bad
  let T:=fun j=>dist (x j) w
  have ne(j):x j≠w:=by intro eq;exact (xr j).2 (eq ▸ ws)
  have tp(j):0<T j:=dist_pos.mpr (ne j)
  have tz:Tendsto T atTop (𝓝 0):=by
    apply squeeze_zero (fun j=>(tp j).le) (fun j=>(small j).le.trans (min_le_left _ _))
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have low(j):η*T j≤ inner ℝ (x j) n:=by
    by_contra! b
    let _:=D.atlas.intrinsicLeafTopology (xr j)
    let _:=D.atlas.intrinsicLeafChartedSpace (xr j)
    let v:IntrinsicBlowdownLeaf D.atlas (x j):=⟨x j,D.atlas.mem_leaf_self _⟩
    have strict:|inner ℝ (x j-w) n|<η*dist (x j) w:=by rw [inner_sub_left,wh,sub_zero,abs_of_nonneg (height j)];exact b
    have lim:=wedge ws nz (wh ▸ flat) (x j) (xr j) (ne j) ((small j).trans_le (min_le_right _ _)) strict
    have eq:=primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas (xr j) v
    change T j*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) v≤48 at lim
    rw [eq] at lim
    have hi: (j:ℝ)+49<T j*chartCurvatureScale (D.atlas.patches (x j) (xr j)).position 0:=blow j
    linarith only [hi,lim,Nat.cast_nonneg (α:=ℝ) j]
  have high(j):inner ℝ (x j) n≤1*T j:=by simpa only [T,one_mul,wh,inner_sub_left,sub_zero,flat.1,mul_one,dist_eq_norm] using real_inner_le_norm (x j-w) n
  exact near_a_true_central_singularity_diverging_distance_weighted_curvature_of_arbitrary_marked_primary_leaves_at_positive_relative_height_forces_a_genuine_secondary_singularity_on_the_positive_unit_sphere D ws wh x xr T tp tz (fun _=>rfl) (fun j=>⟨low j,high j⟩) (fun j=>(by linarith : (j:ℝ)<j+49).trans (blow j))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_true_nonzero_central_flat_singularity_either_the_entire_closed_positive_side_of_the_regular_primary_atlas_has_one_inverse_distance_curvature_bound_or_a_true_intermediate_zoom_has_a_positive_unit_sphere_singularity
