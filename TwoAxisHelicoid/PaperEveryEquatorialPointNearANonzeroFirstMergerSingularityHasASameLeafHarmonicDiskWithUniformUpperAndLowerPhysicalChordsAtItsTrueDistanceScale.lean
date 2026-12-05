import TwoAxisHelicoid.PaperTheAbsoluteDifferentialOfLogHeightAlongTheTruePrimaryLeafInTheEquatorialConeOfAnyNonzeroCentralSingularityIsBoundedByAUniversalMultipleOfInverseSpatialDistance
import TwoAxisHelicoid.HarmonicImmersionReparametrization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_equatorial_regular_point_near_a_nonzero_true_singularity_has_one_genuine_same_leaf_disk_with_two_sided_physical_chords_at_its_spatial_distance_scale
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∃r>0,∃k>0,∀{n w:E3},w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n (inner ℝ w n) →
      ∀x∈D.L\D.P,x≠w → dist x w<‖w‖/4 → |inner ℝ (x-w) n|<η*dist x w →
      ∃Z:ℂ→E3,Z 0=x ∧ ContinuousOn Z (closedBall 0 r) ∧
        (∀z∈closedBall 0 r,Z z∈D.atlas.leaf x) ∧
        (∀m:E3,HarmonicOnNhd (fun z=>inner ℝ m (Z z)) (ball 0 r)) ∧
        ∀u∈closedBall (0:ℂ) r,∀v∈closedBall 0 r,(k*dist x w)*dist u v≤dist (Z u) (Z v) ∧
          dist (Z u) (Z v)≤(80*k*dist x w)*dist u v:=by
  obtain ⟨η,ep,wedge⟩:=every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨d,k,dp,ds,kp,patch⟩:=a_proportional_window_of_true_original_material_curvature_gives_a_genuine_same_leaf_normalized_gauss_disk_with_physical_scale_one_fixed_multiple_of_the_window_length s D.finer D.atlas D.singular D.hits D.outside η 48 ep
  obtain ⟨r,rp,rs,chords⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  refine ⟨η,ep,r,rp,d*k/4,by positivity,?_⟩
  intro n w ws nz flat x xr ne near low
  let ρ:=dist x w
  have rp0:0<ρ:=dist_pos.mpr ne
  obtain ⟨Q,g,leaf,ga,gb,dg⟩:=patch x xr ρ rp0 (wedge ws nz flat x ne near low).2
  let t:=fun z:ℂ=>d • z
  have an(z:ℂ):AnalyticAt ℂ t z:=by
    change AnalyticAt ℂ (fun z:ℂ=>(d:ℂ)*z) z
    exact analyticAt_const.mul analyticAt_id
  have maps{z:ℂ}(hz:z∈ball 0 (1/4096:ℝ)):t z∈ball 0 d:=by
    apply mem_ball_zero_iff.mpr
    change ‖d • z‖<d
    rw [norm_smul,Real.norm_of_nonneg dp.le]
    have u:‖z‖<1:=(mem_ball_zero_iff.mp hz).trans (by norm_num)
    simpa using mul_lt_mul_of_pos_left u dp
  let Z:=fun z=>coordinateToEuclidean (Q.position (t z))
  have zd(z:ℂ)(hz:z∈ball 0 (1/4096:ℝ)):
      HasFDerivAt Z ((d*k*ρ) • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple ((g ∘ t) z) 1))) z:=by
    have val:=(coordinateToEuclidean.hasFDerivAt.comp (t z) (dg _ (maps hz))).comp z ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul d)
    have e:(d*k*ρ) • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple ((g ∘ t) z) 1))=(coordinateToEuclidean.comp ((k*ρ) • nullRealDerivative (finiteGaussTriple (g (t z)) 1))).comp (d • ContinuousLinearMap.id ℝ ℂ):=by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_smul,Function.comp_apply]
      rw [show d*k*ρ=d*(k*ρ) by ring]
    rw [e]
    exact val
  have ch:=chords (g ∘ t) Z (d*k*ρ) (by positivity) (fun z hz=>(ga _ (maps hz)).comp (an z)) (fun z hz=>gb _ (maps hz)) zd
  have small:closedBall (0:ℂ) r⊆ball 0 (1/4096):=closedBall_subset_ball rs
  refine ⟨Z,?_,fun z hz=>(zd z (small hz)).continuousAt.continuousWithinAt,fun z hz=>leaf _ (ball_subset_closedBall (maps (small hz))),?_,?_⟩
  · simpa [Z,t] using Q.center
  · intro m z hz
    let L:=innerSL ℝ m
    have source:t z∈ball 0 (1/4096:ℝ):=ball_subset_ball ds.le (maps (small (ball_subset_closedBall hz)))
    exact harmonic_scalar_comp_analytic (((Q.harmonic _ source).comp_CLM coordinateToEuclidean).comp_CLM L) (an z)
  · intro u hu v hv
    rw [show d*k/4*dist x w=d*k*ρ/4 by dsimp only [ρ];ring,show 80*(d*k/4)*dist x w=20*(d*k*ρ) by dsimp only [ρ];ring]
    exact ch u hu v hv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_equatorial_regular_point_near_a_nonzero_true_singularity_has_one_genuine_same_leaf_disk_with_two_sided_physical_chords_at_its_spatial_distance_scale
