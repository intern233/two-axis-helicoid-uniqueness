import TwoAxisHelicoid.PaperOnAnyCompletelyRegularHorizontalLevelOfATranslatedOriginalScalingSequenceOneActualFlatGermNecessarilyFillsTheWholePlaneWithoutAdditionalUniformChartAssumptions
import TwoAxisHelicoid.RegularChartNormalStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- Distinct flat actual disks meeting at one spatial point in a common
centered sequence have the same unoriented plane normal. -/
theorem two_genuine_flat_germs_on_the_same_translated_original_sequence_meeting_at_one_point_have_parallel_unit_normals
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    {m n x:E3}(mu:‖m‖=1)(nu:‖n‖=1){h k:ℝ}
    (gm:HasCenteredOriginalFlatGerm s q b l m h x)(gn:HasCenteredOriginalFlatGerm s q b l n k x):
    n=m ∨ n= -m := by
  obtain ⟨Q,u,inside,atU,germ⟩:=gm
  let D:=coordinateToEuclidean.comp (fderiv ℝ Q.position u)
  have diff:=coordinateToEuclidean.hasFDerivAt.comp u (Q.analytic u inside).differentiableAt.hasFDerivAt
  have orth(p:E3)(c:ℝ)(fixed:∀ᶠ z in 𝓝 u,inner ℝ p (coordinateToEuclidean (Q.position z))=c):
      ∀v:ℂ,inner ℝ (D v) p=0:=by
    have jet:=((innerSL ℝ p).hasFDerivAt.comp u diff).fderiv
    have zero: fderiv ℝ ((innerSL ℝ p) ∘ coordinateToEuclidean ∘ Q.position) u=0:=by
      have eqat:((innerSL ℝ p) ∘ coordinateToEuclidean ∘ Q.position)=ᶠ[𝓝 u] fun _=>c:=fixed
      rw [eqat.fderiv_eq];simp
    intro v
    have eq:=DFunLike.congr_fun (jet.symm.trans zero) v
    exact (real_inner_comm p (D v)).trans eq
  apply regular_plane_unit_normal_choices (surfaceCartesianEquiv.symm.injective.comp (Q.regular u inside)) mu nu (orth m h germ)
  apply orth n k
  have all:=Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n k inside (atU ▸ gn)
  filter_upwards [isOpen_ball.mem_nhds inside] with z hz
  exact all z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_genuine_flat_germs_on_the_same_translated_original_sequence_meeting_at_one_point_have_parallel_unit_normals
