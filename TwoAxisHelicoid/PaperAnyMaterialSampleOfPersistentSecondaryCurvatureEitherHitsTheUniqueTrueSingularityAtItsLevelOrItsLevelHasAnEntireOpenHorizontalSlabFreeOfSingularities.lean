import TwoAxisHelicoid.PaperAtAnyRegularButPersistentlyCurvedMaterialOriginOfAFirstMergerSecondaryZoomAWholeInfinitePositiveWidthHorizontalSlabAcrossTheOriginHasNoTrueSecondaryCurvatureSingularities
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem any_material_mark_with_persistent_secondary_curvature_either_hits_the_unique_singularity_at_its_height_or_lies_in_an_entire_open_horizontal_slab_of_regular_heights
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p q:ℕ→s.carrier){c:ℕ→ℝ}(grow:Tendsto c (D.l:Filter ℕ) atTop){y:E3}:
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y)→
    (∃d>0,∀ᶠ i in (D.l:Filter ℕ),d≤(c i)⁻¹*κ i (q i))→
    (∀x∈S,inner ℝ x n=inner ℝ y n→x=y) ∧
    (y∈S ∨ ∃η>0,∀x∈S,η≤|inner ℝ x n-inner ℝ y n|) := by
  intro X o Z S κ ow here
  rintro ⟨d,dp,low⟩
  let t:=fun i=>if 0<c i then (c i)⁻¹ else 1
  have tp(i:ℕ):0<t i:=by dsimp only [t];split <;> positivity
  have pos:=grow.eventually_gt_atTop 0
  have same:t=ᶠ[(D.l:Filter ℕ)] (fun i=>(c i)⁻¹):=pos.mono fun i ci=>by dsimp only [t];rw [ite_eq_left ci]
  have shr:=tendsto_inv_atTop_zero.comp grow
  have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=shr.congr' same.symm
  let Y:=fun i=>centeredCurvatureDilation s.position (p i) (a i/t i)
  have loc:Tendsto (fun i=>coordinateToEuclidean (Y i (q i))) (D.l:Filter ℕ) (𝓝 y):=here.congr' (same.mono fun i eq=>by
    dsimp only [Z,Y,centeredCurvatureDilation,o,X]
    rw [map_smul,map_sub,←smul_sub,smul_smul,eq,div_inv_eq_mul,mul_comm])
  have unique(x:E3)(xs:x∈S)(equal:inner ℝ x n=inner ℝ y n):x=y:=by
    by_contra diff
    have hit:x∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ):=by
      intro r rp H
      filter_upwards [xs r rp H,same] with i ⟨v,hv,high⟩ eq
      exact ⟨v,eq.symm ▸ hv,eq.symm ▸ high⟩
    have all:∀z∈({y}:Set E3),inner ℝ n z=inner ℝ n x ∧ z≠x:=by
      intro z hz
      rw [mem_singleton_iff.mp hz]
      exact ⟨by rw [real_inner_comm y n,real_inner_comm x n];exact equal.symm,Ne.symm diff⟩
    obtain ⟨U,op,sub,small⟩:=every_compact_subset_of_a_true_secondary_singular_plane_away_from_its_singular_point_has_a_neighborhood_with_uniformly_arbitrarily_small_curvature_on_all_original_sheets D nz wh flat normal p tp tz ow x hit {y} isCompact_singleton all d dp
    have no:∀ᶠ i in (D.l:Filter ℕ),False:=by
      filter_upwards [small,loc.eventually (op.mem_nhds (sub (mem_singleton y))),low,same,pos] with i bound inside lower eq ci
      have upper:=bound (q i) inside
      rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) (q i) (div_pos (D.marks.positive i) (tp i))] at upper
      have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 (q i)
      simp only [sub_zero] at scale
      change d≤(c i)⁻¹*surfaceCurvatureScale (fun v=>a i • s.position v) (q i) at lower
      rw [scale,←eq] at lower
      rw [div_div_eq_mul_div,mul_comm (surfaceCurvatureScale s.position (q i)) (t i),mul_div_assoc] at upper
      exact lower.not_gt upper
    exact no.exists.elim (fun _ f=>f)
  refine ⟨unique,?_⟩
  by_cases ys:y∈S
  · exact Or.inl ys
  right
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have closed:=(graph D nz wh flat normal (pos.mono fun _ hp=>inv_pos.mpr hp) shr ow).2.2.2.2.2
  have out:inner ℝ y n∉(fun z:E3=>inner ℝ z n) '' S:=fun ⟨v,vs,eq⟩=>ys (unique v vs eq ▸ vs)
  obtain ⟨η,ep,ballsub⟩:=Metric.isOpen_iff.mp closed.isOpen_compl _ out
  refine ⟨η,ep,?_⟩
  intro x xs
  by_contra! small
  have inBall:inner ℝ x n∈ball (inner ℝ y n) η:=by rwa [mem_ball,Real.dist_eq]
  exact (ballsub inBall) ⟨x,xs,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_material_mark_with_persistent_secondary_curvature_either_hits_the_unique_singularity_at_its_height_or_lies_in_an_entire_open_horizontal_slab_of_regular_heights
