import TwoAxisHelicoid.PaperNoConnectedOriginalMaterialSetOfAnyLengthInsideABoundedThinAffineSliceMissingASecondaryCurvatureNodeCanCrossBothSidesOfThatNodesSingularHeight
import TwoAxisHelicoid.PaperOneRealShallowTransverseSectionOfEachCompactStarShapedPatchOfAPuncturedSecondarySingularPlaneCanBeChosenThroughAnySpecifiedMovingOriginalMarkConvergingToItsInterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Topology Filter InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval

/-- Even one-sided departure is impossible in a bounded thin test slice
which misses the unique exceptional point. One uniform input tolerance
works for all connected material subsets, all their sizes and all their marks
on the same original sequence. The slice width is fixed before that tolerance. -/
theorem any_connected_original_material_set_in_a_bounded_thin_affine_slice_avoiding_a_secondary_puncture_that_meets_a_sufficiently_small_height_band_stays_uniformly_at_that_singular_height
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
    ∃δ>0,∀ε>0,∃η>0,∀ᶠ i in (D.l:Filter ℕ),∀C:Set s.carrier,IsPreconnected C →
      (∀q∈C,‖Z i q‖≤B ∧ |inner ℝ m (Z i q)-c|<δ) →
      (∃q∈C,|H (Z i q)-H z|<η) → ∀q∈C,|H (Z i q)-H z|<ε := by
  classical
  intro o b Z S H here z zs m mu c B miss
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let P:=concentrationPlaneProjection flat.1
  obtain ⟨d,dp,W,wc,conv,avoid,guard⟩:=one_compact_convex_projected_window_disjoint_from_a_puncture_guards_the_entire_middle_of_every_bounded_thin_affine_slice_missing_it flat.1 mu z c B miss
  refine ⟨d/2,half_pos dp,?_⟩
  intro ε ep
  let e:=fun k:ℕ=>1/((k:ℝ)+1)
  let Bad:=fun k i (v:Set s.carrier × s.carrier)=>IsPreconnected v.1 ∧
    (∀q∈v.1,‖Z i q‖≤B ∧ |inner ℝ m (Z i q)-c|<d/2) ∧ v.2∈v.1 ∧
    |H (Z i v.2)-H z|<e k ∧ ¬∀q∈v.1,|H (Z i q)-H z|<ε
  by_contra fail
  have each(k:ℕ):∀ᶠ i in (D.l:Filter ℕ),∃v,Bad k i v:=by
    have ek:0<e k:=by dsimp only [e];positivity
    have no:¬∀ᶠ i in (D.l:Filter ℕ),∀C:Set s.carrier,IsPreconnected C →
      (∀q∈C,‖Z i q‖≤B ∧ |inner ℝ m (Z i q)-c|<d/2) →
      (∃q∈C,|H (Z i q)-H z|<e k) → ∀q∈C,|H (Z i q)-H z|<ε:=fun good=>fail ⟨e k,ek,good⟩
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i notgood
    simp only [not_forall] at notgood
    obtain ⟨C,conn,contained,⟨v,vc,vh⟩,out⟩:=notgood
    obtain ⟨u,ui,under⟩:=out
    exact ⟨(C,v),conn,contained,vc,vh,fun all=>under (all u ui)⟩
  obtain ⟨k,kg,found⟩:=diverging_diagonal_of_eventually_each D.finer (fun k i=>∃v,Bad k i v) each
  let pick:=fun i=>if good:∃v,Bad (k i) i v then good.choose else (∅,p i)
  have bad:∀ᶠ i in (D.l:Filter ℕ),Bad (k i) i (pick i):=by
    filter_upwards [found] with i fi
    simpa only [pick,dite_eq_left fi] using fi.choose_spec
  let q:=fun i=>(pick i).2
  let C:=fun i=>(pick i).1
  have bounded:∀ᶠ i in (D.l:Filter ℕ),Z i (q i)∈closedBall (0:E3) B:=bad.mono (fun _ h=>mem_closedBall_zero_iff.mpr (h.2.1 _ h.2.2.1).1)
  obtain ⟨x,xb,limit⟩:=(isCompact_closedBall (0:E3) B).ultrafilter_le_nhds' (D.l.map (fun i=>Z i (q i))) bounded
  have lim:Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x):=limit
  have hm:Tendsto (fun i=>H (Z i (q i))) (D.l:Filter ℕ) (𝓝 (H x)):=tendsto_const_nhds.inner (𝕜:=ℝ) lim
  have eq:H x=H z:=by
    apply tendsto_nhds_unique hm
    apply Metric.tendsto_nhds.mpr
    intro r rp
    filter_upwards [bad,((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp kg).eventually_lt_const rp] with i hi small
    exact (show dist (H (Z i (q i))) (H z)<e (k i) by simpa only [Real.dist_eq,q] using hi.2.2.2.1).trans small
  have mc:Tendsto (fun i=>|inner ℝ m (Z i (q i))-c|) (D.l:Filter ℕ) (𝓝 |inner ℝ m x-c|):=((tendsto_const_nhds.inner (𝕜:=ℝ) lim).sub_const c).abs
  have mx:|inner ℝ m x-c|≤d/2:=le_of_tendsto mc (bad.mono (fun _ hi=>(hi.2.1 _ hi.2.2.1).2.le))
  have ix:P x∈interior W:=guard _ (mem_closedBall_zero_iff.mp xb) (mx.trans_lt (half_lt_self dp)) (by change |H x-H z|≤d;rw [eq,sub_self,abs_zero];exact dp.le)
  let α:=min d ε
  have pos:0<α:=lt_min dp ep
  have sections:=any_mark_converging_to_the_interior_of_a_compact_star_shaped_piece_of_a_punctured_secondary_singular_level_lies_on_a_single_shallow_transverse_section_covering_that_patch D nz wh flat normal p tp tz here z zs W wc avoid q x lim eq ix (fun u iu j=>conv.add_smul_sub_mem (interior_subset ix) iu j.property) α pos
  obtain ⟨i,f,⟨F,present,graph⟩⟩:=(bad.and sections).exists
  have emb:IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (div_pos (D.marks.positive i) (tp i))).isEmbedding
  have contains:(C i∩range F).Nonempty:=⟨q i,f.2.2.1,present⟩
  have capture:=a_compact_shallow_material_section_containing_one_mark_captures_an_entire_connected_material_set_whose_middle_band_projects_inside_its_domain (Z i) emb flat.1 (H z) wc F graph f.1 (fun u ui middle=>guard _ (f.2.1 _ ui).1 ((f.2.1 _ ui).2.trans (half_lt_self dp)) (middle.trans (min_le_left _ _))) contains
  apply f.2.2.2.2
  intro u ui
  obtain ⟨v,rfl⟩:=capture ui
  exact (graph v).2.1.trans_le (min_le_right _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_connected_original_material_set_in_a_bounded_thin_affine_slice_avoiding_a_secondary_puncture_that_meets_a_sufficiently_small_height_band_stays_uniformly_at_that_singular_height
