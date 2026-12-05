import TwoAxisHelicoid.PaperEveryNonconstantLinearHeightOfAnEntireHarmonicImmersionHasATransversePlaneIntersectionAwayFromAnyOneMarkedSpatialPoint
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem every_entire_harmonic_immersion_sampled_in_position_and_normal_by_one_quadratically_controlled_unmarked_original_blowdown_is_contained_in_an_affine_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){C R₀:ℝ}(cp:0<C)
    (quad:∀p:s.carrier,R₀≤‖coordinateToEuclidean (s.position p)‖→
      ‖coordinateToEuclidean (s.position p)‖*surfaceCurvatureScale s.position p≤C)
    {a:ℕ→ℝ}(pos:∀i,0<a i)(small:Tendsto a atTop (𝓝 0))
    {Z W:ℂ→E3}(harm:∀z,HarmonicAt Z z)(imm:∀z,Injective (fderiv ℝ Z z))
    (orth:∀z v,inner ℝ (fderiv ℝ Z z v) (W z)=0)
    (samples:∀z:ℂ,∃p:ℕ→s.carrier,
      Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 (Z z)) ∧
      Tendsto (fun i=>N (coordinateToEuclidean (s.position (p i)))) atTop (𝓝 (W z))):
    ∃m:E3,‖m‖=1 ∧ ∀z:ℂ,inner ℝ m (Z z)=inner ℝ m (Z 0):=by
  obtain ⟨φ,S,L,l,mono,_,_,_,_,fine,bl,rg,ht,off,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos small
  have sh:=small.comp mono.tendsto_atTop
  obtain ⟨m,cent,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A bl rg ht off
  have core:=quadratic_decay_implies_blowdown_S_subset_origin s cp quad A.positive sh bl
  refine ⟨m,cent.1,?_⟩
  by_contra! bad
  obtain ⟨u,ne⟩:=bad
  let T:=innerSL ℝ m
  obtain ⟨z,zn,z0,dn⟩:=every_nonconstant_linear_height_of_an_entire_harmonic_immersion_meets_its_zero_plane_transversely_away_from_the_spatial_origin harm imm T ⟨u,0,ne⟩
  have level:inner ℝ (Z z) m=0:=(real_inner_comm m (Z z)).trans z0
  have zs:Z z∉S:=fun h=>zn (core h)
  obtain ⟨p,xlim,nlim⟩:=samples z
  let v:=fun j=>N (coordinateToEuclidean (s.position (p (φ j))))
  have hp:Tendsto (fun j=>a (φ j) • coordinateToEuclidean (s.position (p (φ j)))) (l:Filter ℕ) (𝓝 (Z z)):=(xlim.comp mono.tendsto_atTop).mono_left fine
  have nv:Tendsto v (l:Filter ℕ) (𝓝 (W z)):=(nlim.comp mono.tendsto_atTop).mono_left fine
  have parallel:W z=m ∨ W z= -m:=by
    by_contra! apart
    let r:=min ‖W z-m‖ ‖W z+m‖/2
    have one:0<‖W z-m‖:=norm_pos_iff.mpr (sub_ne_zero.mpr apart.1)
    have two:0<‖W z+m‖:=norm_pos_iff.mpr (fun e=>apart.2 (eq_neg_of_add_eq_zero_left e))
    have rlt:=half_lt_self (lt_min one two)
    have rp:0<r:=half_pos (lt_min one two)
    have lower₁:=((nv.sub (tendsto_const_nhds (x:=m))).norm).eventually_const_lt (rlt.trans_le (min_le_left _ _))
    have lower₂:=((nv.add (tendsto_const_nhds (x:=m))).norm).eventually_const_lt (rlt.trans_le (min_le_right _ _))
    obtain ⟨U,uo,ins,all⟩:=compact_regular_flat_level_controls_every_original_normal s normal fine A rg ht off cent
      (isCompact_singleton (x:=Z z)) (by rintro _ rfl;exact ⟨level,zs⟩) rp
    obtain ⟨i,hi,a₁,a₂,ok⟩:=(all.and (lower₁.and (lower₂.and (hp.eventually (uo.mem_nhds (ins (mem_singleton _))))))).exists
    rcases hi (p (φ i)) ok with h|h
    · exact a₁.not_gt h
    · exact a₂.not_gt h
  apply dn
  rw [(T.hasFDerivAt.comp z ((harm z).1.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
  ext v
  change inner ℝ m (fderiv ℝ Z z v)=0
  rw [real_inner_comm]
  rcases parallel with yes|yes
  · simpa only [yes] using orth z v
  · simpa only [yes,inner_neg_right,neg_eq_zero] using orth z v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_entire_harmonic_immersion_sampled_in_position_and_normal_by_one_quadratically_controlled_unmarked_original_blowdown_is_contained_in_an_affine_plane
