import TwoAxisHelicoid.PaperACompactGenuineShallowMaterialGraphPreventsEveryConnectedOriginalSetWhoseMiddleHeightBandProjectsIntoItsInteriorFromCrossingBothSidesRegardlessOfPathLength
import TwoAxisHelicoid.PaperAnyBoundedThinAffineSliceMissingThePunctureOfAHorizontalPlaneHasItsWholeMiddleBandStrictlyInsideOneCompactConvexProjectionWindowMissingThatPuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Topology Filter InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval

/-- A whole connected original material set of unrestricted length, branching
and topology cannot cross a singular level in a bounded thin affine slice
disjoint from its puncture. The permitted slice width is independent of the
arbitrarily small signed height separation to be tested on its two sides. -/
theorem no_connected_original_material_set_in_a_bounded_thin_affine_slice_missing_an_actual_secondary_singularity_can_cross_both_sides_of_its_singular_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀z∈S,∀{m:E3},‖m‖=1→∀(c B:ℝ),inner ℝ m z≠c→
    ∃δ>0,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀C:Set s.carrier,IsPreconnected C →
      (∀q∈C,‖Z i q‖≤B ∧ |inner ℝ m (Z i q)-c|<δ) →
      ¬((∃q∈C,H (Z i q)<H z-ε) ∧ (∃q∈C,H z+ε<H (Z i q))) := by
  intro o b Z S H here z zs m mu c B miss
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  obtain ⟨δ,dp,W,wc,conv,avoid,guard⟩:=one_compact_convex_projected_window_disjoint_from_a_puncture_guards_the_entire_middle_of_every_bounded_thin_affine_slice_missing_it flat.1 mu z c B miss
  have sections(α:ℝ)(pos:0<α):∀ᶠ i in (D.l:Filter ℕ),∃F:C(W,s.carrier),∀v:W,
      P (Z i (F v))=v.val ∧ |H (Z i (F v))-H z|<α ∧ F v∈OriginalProjectionChartRegion (P ∘ Z i):=by
    by_cases nonempty:W.Nonempty
    · obtain ⟨v,iv⟩:=nonempty
      let x:=H z • n+J v
      have per:inner ℝ (J v) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 _).property
      have xh:H x=H z:=by
        dsimp only [H,x] at *
        rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one,real_inner_comm (J v) n,per,add_zero]
      have px:P x=v:=by dsimp only [x];rw [map_add,map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,zero_add];exact (concentrationPlaneProjection_properties flat.1).1 _
      exact every_compact_star_shaped_piece_of_a_true_secondary_singular_level_avoiding_its_puncture_has_an_actual_transverse_material_section_with_arbitrarily_small_height D nz wh flat normal p tp tz here z zs W wc avoid x xh (px.symm ▸ iv) (fun u iu j=>conv.add_smul_sub_mem (px.symm ▸ iv) iu j.property) α pos
    · exact Eventually.of_forall fun i=>⟨ContinuousMap.const W (p i),fun y=>(nonempty ⟨y,y.property⟩).elim⟩
  refine ⟨δ,dp,?_⟩
  intro ε ep
  let α:=min ε δ
  have pos:0<α:=lt_min ep dp
  filter_upwards [sections α pos] with i row
  obtain ⟨F,graph⟩:=row
  intro C con contained both
  have emb:IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (div_pos (D.marks.positive i) (tp i))).isEmbedding
  apply a_compact_shallow_material_section_blocks_every_connected_material_set_whose_middle_height_band_projects_inside_its_domain (Z i) emb flat.1 (H z) wc F pos graph con
    (fun v vc band=>guard _ (contained v vc).1 (contained v vc).2 (band.trans (min_le_right ε δ)))
  obtain ⟨⟨l,lc,low⟩,⟨u,uc,high⟩⟩:=both
  exact ⟨⟨l,lc,low.trans_le (sub_le_sub_left (min_le_left ε δ) (H z))⟩,⟨u,uc,(add_le_add_right (min_le_left ε δ) (H z)).trans_lt high⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_connected_original_material_set_in_a_bounded_thin_affine_slice_missing_an_actual_secondary_singularity_can_cross_both_sides_of_its_singular_height
