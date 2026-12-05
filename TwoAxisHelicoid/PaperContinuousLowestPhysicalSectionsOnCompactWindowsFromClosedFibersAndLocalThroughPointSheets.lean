import TwoAxisHelicoid.PaperEveryRegularPointOfAFlatLevelHasControlledExactOriginalSheetsAcrossAnyCompactPlanarPieceInOnePhysicalWindow
import TwoAxisHelicoid.PaperEveryRegularPointOfAnActualArbitrarilyOrientedFlatBlowdownPlaneHasOriginalMaterialOnItsExactNormalFiberAtArbitrarilySmallHeights
import TwoAxisHelicoid.PaperEveryCompactRegularPartOfOneActualFlatBlowdownPlaneHasAUniformPhysicalTubeWhereAllOriginalSheetsHaveSmallCurvatureAndNearlyPolarNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace
/-- A local upper section and closed, uniformly bounded fibers make a lowest
sheet continuous where the section passes through its lowest point. -/
theorem a_minimizing_fiber_height_is_continuous_at_each_mark_where_it_has_a_continuous_local_majorant
    {A:Type*}[TopologicalSpace A][CompactSpace A][T2Space A]{S:Set (A×ℝ)}
    (closed:IsClosed S)(f:A→ℝ){l u:ℝ}
    (minim:∀y,f y∈Icc l u ∧ (y,f y)∈S ∧ ∀b∈Icc l u,(y,b)∈S→f y≤b)
    (x:A)(v:A→ℝ)(cv:ContinuousAt v x)(eq:v x=f x)(major:∀ᶠ y in 𝓝 x,f y≤v y):
    ContinuousAt f x:=by
  apply tendsto_order.mpr
  constructor
  · intro t low
    let B:Set (A×ℝ):=(univ ×ˢ Icc l (min t u))∩S
    have comp:IsCompact B:=(isCompact_univ.prod isCompact_Icc).inter_right closed
    have avoid:x∉Prod.fst '' B:=by
      rintro ⟨⟨p,b⟩,hb,rfl⟩
      obtain ⟨_,lo,hi⟩:=hb.1
      have val: f p≤b:=(minim p).2.2 b ⟨lo,hi.trans (min_le_right _ _)⟩ hb.2
      exact low.not_ge (val.trans (hi.trans (min_le_left _ _)))
    filter_upwards [(comp.image continuous_fst).isClosed.isOpen_compl.mem_nhds avoid] with y hy
    by_contra! small
    apply hy
    exact ⟨(y,f y),⟨⟨mem_univ _,(minim y).1.1,le_min small (minim y).1.2⟩,(minim y).2.1⟩,rfl⟩
  · intro t wide
    have near:=cv (Iio_mem_nhds (eq ▸ wide))
    filter_upwards [major,near] with y comp small
    exact comp.trans_lt small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_minimizing_fiber_height_is_continuous_at_each_mark_where_it_has_a_continuous_local_majorant
