import TwoAxisHelicoid.PaperNearEveryCompactPortionOfThePuncturedPlaneThroughASecondaryCurvatureSingularityAllOriginalCurvaturesAreUniformlyArbitrarilySmall
import TwoAxisHelicoid.PaperEveryFirstMergerHasAnUpperVariationalSpiralCoreWithARegularSpatialCurvatureNeighborhoodWhereFailureOfThePositiveTestProducesAGenuineSecondarySingularityInABoundedAnnulusInItsOwnCurvatureScale
set_option maxHeartbeats 650000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At a regular material center with curvature bounded below in the
secondary scale, horizontal planes through true singularities cannot
accumulate at the center's height. The slab is unbounded transversely. -/
theorem at_a_regular_but_persistently_curved_material_origin_of_a_first_merger_secondary_zoom_a_whole_infinite_horizontal_slab_across_the_origin_contains_no_true_secondary_curvature_singularities
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀ᶠ i in (D.l:Filter ℕ),0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→(0:E3)∉S→(∃d>0,∀ᶠ i in (D.l:Filter ℕ),d≤t i*κ i (p i))→
    ∃η>0,∀x∈S,η≤|inner ℝ x n| := by
  intro o S κ ow reg
  rintro ⟨d,dp,low⟩
  let u:=fun i=>if 0<t i then t i else 1
  have up(i:ℕ):0<u i:=by dsimp only [u];split <;> first | assumption | norm_num
  have same:u=ᶠ[(D.l:Filter ℕ)] t:=tp.mono fun i pos=>by dsimp only [u];rw [ite_eq_left pos]
  have uz:Tendsto u (D.l:Filter ℕ) (𝓝 0):=tz.congr' same.symm
  let S':=ActualSecondaryCurvatureConcentrations s a u o (D.l:Filter ℕ)
  have lift(x:E3)(hit:x∈S):x∈S':=by
    intro r rp H
    filter_upwards [hit r rp H,same] with i ⟨v,hv,qv⟩ eq
    exact ⟨v,eq.symm ▸ hv,eq.symm ▸ qv⟩
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have closed:= (graph D nz wh flat normal tp tz ow).2.2.2.2.2
  let h:=fun x:E3=>inner ℝ x n
  have exclude:(0:ℝ)∉h '' S:=by
    rintro ⟨x,xs,level⟩
    have nonzero:x≠0:=fun e=>reg (e ▸ xs)
    have leveled:∀y∈({0}:Set E3),inner ℝ n y=inner ℝ n x ∧ y≠x:=by
      intro y hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨by rw [inner_zero_right,real_inner_comm x n];exact level.symm,Ne.symm nonzero⟩
    obtain ⟨U,_,sub,small⟩:=every_compact_subset_of_a_true_secondary_singular_plane_away_from_its_singular_point_has_a_neighborhood_with_uniformly_arbitrarily_small_curvature_on_all_original_sheets D nz wh flat normal p up uz ow x (lift x xs) {0} isCompact_singleton leveled d dp
    have inside:(0:E3)∈U:=sub (mem_singleton 0)
    have imp:∀ᶠ i in (D.l:Filter ℕ),False:=by
      filter_upwards [small,low,same] with i upper lower eq
      have bp:=div_pos (D.marks.positive i) (up i)
      have loc:coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/u i) (p i))=0:=by simp only [centeredCurvatureDilation,sub_self,smul_zero,map_zero]
      have no:=upper (p i) (loc ▸ inside)
      rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) (p i) bp] at no
      have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 (p i)
      simp only [sub_zero] at scale
      change d≤t i*surfaceCurvatureScale (fun v=>a i • s.position v) (p i) at lower
      rw [scale,←eq] at lower
      rw [div_div_eq_mul_div,mul_comm (surfaceCurvatureScale s.position (p i)) (u i),mul_div_assoc] at no
      exact lower.not_gt no
    exact imp.exists.elim (fun _ h=>h)
  have closedH:IsClosed (h '' S):=closed
  obtain ⟨η,ep,ballsub⟩:=Metric.isOpen_iff.mp closedH.isOpen_compl 0 exclude
  refine ⟨η,ep,?_⟩
  intro x hit
  by_contra! small
  have inc:h x∈ball 0 η:=by rwa [mem_ball,dist_zero_right,Real.norm_eq_abs]
  exact (ballsub inc) ⟨x,hit,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_a_regular_but_persistently_curved_material_origin_of_a_first_merger_secondary_zoom_a_whole_infinite_horizontal_slab_across_the_origin_contains_no_true_secondary_curvature_singularities
