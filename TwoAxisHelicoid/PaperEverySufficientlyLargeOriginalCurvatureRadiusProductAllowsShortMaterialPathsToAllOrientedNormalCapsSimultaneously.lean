import TwoAxisHelicoid.PaperHighOriginalCurvatureForcesEveryFixedOrientedNormalCapAlongAShortMaterialPathAtTheSameCurvatureScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The radius-curvature threshold is independent of the requested
direction. Every direction can be reached starting from the same seed
with the same genuine physical path-length budget. -/
theorem a_single_exterior_seed_with_large_curvature_radius_product_has_short_material_paths_to_every_oriented_normal_cap
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (ε:ℝ) (ep:0<ε):
    ∃ A B:ℝ,0≤A ∧ 0<B ∧ ∀(p:s.carrier)(r:ℝ),0<r → A+r<‖coordinateToEuclidean (s.position p)‖ →
      B<r*surfaceCurvatureScale s.position p → ∀n:E3,‖n‖=1 →
      ∃q:s.carrier,HasShortPhysicalPath (coordinateToEuclidean ∘ s.position) p q r ∧
        dist (N (coordinateToEuclidean (s.position q))) n<ε:=by
  classical
  obtain ⟨T,sub,fin,covers⟩:=(isCompact_sphere (0:E3) 1).finite_cover_balls (half_pos ep)
  have each(t:T):=large_exterior_material_curvature_forces_every_prescribed_oriented_normal_cap_within_the_same_intrinsic_physical_radius
    s hs normal hS t (mem_sphere_zero_iff_norm.mp (sub t.property)) (ε/2) (half_pos ep)
  choose A B _an _bp estimate using each
  let _ : Finite T:=fin
  obtain ⟨a,ha⟩:=(finite_range A).bddAbove
  obtain ⟨b,hb⟩:=(finite_range B).bddAbove
  refine ⟨max a 0,max b 1,le_max_right _ _,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro p r rp far big n unit
  obtain ⟨m,mt,near⟩:=mem_iUnion₂.mp (covers (mem_sphere_zero_iff_norm.mpr unit))
  let t:T:=⟨m,mt⟩
  have aa:A t≤a:=ha (mem_range_self t)
  have bb:B t≤b:=hb (mem_range_self t)
  have hit:∃q:s.carrier,HasShortPhysicalPath (coordinateToEuclidean ∘ s.position) p q r ∧
      dist (N (coordinateToEuclidean (s.position q))) m<ε/2:=by
    by_contra! never
    have up:=estimate t p r rp (by linarith only [aa,le_max_left a 0,far]) never
    exact big.not_ge (up.trans (bb.trans (le_max_left _ _)))
  obtain ⟨q,path,angle⟩:=hit
  refine ⟨q,path,?_⟩
  have d:=mem_ball.mp near
  linarith only [dist_triangle (N (coordinateToEuclidean (s.position q))) m n,dist_comm m n,d,angle]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_exterior_seed_with_large_curvature_radius_product_has_short_material_paths_to_every_oriented_normal_cap
