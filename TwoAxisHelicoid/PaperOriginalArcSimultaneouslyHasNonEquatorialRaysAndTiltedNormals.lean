import TwoAxisHelicoid.PaperEveryIdealArcHasGenuineGaussTiltOnTheOriginalSurface
import TwoAxisHelicoid.PaperUnconditionalOriginalTwoAxisEquatorialEstimates
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Each material arc contains actual points arbitrarily far out with
both normalized spatial height and unoriented Gauss tilt bounded below
by positive arc-dependent constants. -/
theorem actual_ideal_arcs_have_simultaneous_spatial_and_Gauss_excursions
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (induced:IsComplexStructureOf M N S)
    (j:s.carrier≃ₜM) (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rR:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (k:Fin 3) :
    let X:=coordinateToEuclidean ∘ s.position
    let m:E3:=EuclideanSpace.single k 1
    (∀η:ℝ,0<η → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
        ‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η) →
    ∀u:ℂ,‖u‖=r → ∀V∈𝓝 u,∃η>0,∃δ>0,∀B t:ℝ,r<t →
        ∃q:s.carrier,j q∈d.source ∧ d (j q)∈V ∧ ‖d (j q)‖<t ∧ B<‖X q‖ ∧
          η≤‖N (X q)-m‖ ∧ η≤‖N (X q)+m‖ ∧ δ≤|inner ℝ (‖X q‖⁻¹ • X q) m| := by
  let _:=S
  intro X m equator u hu V nv
  obtain ⟨η,ep,witness⟩:=every_actual_finite_modulus_ideal_arc_has_nonvanishing_unoriented_Gauss_tilt
    ⟨s,hs⟩ normal induced d atlas core r R rp rR target k u hu V nv
  obtain ⟨δ,dp,C,_,flat⟩:=equator η ep
  refine ⟨η,ep,δ,dp,?_⟩
  intro B t rt
  have proper:IsProperMap X:=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap
  let K:=j '' (X ⁻¹' closedBall (0:E3) (max B C))
  have compact:IsCompact K:=(proper.isCompact_preimage (isCompact_closedBall _ _)).image j.continuous
  obtain ⟨D,rd,away⟩:=cofinal K compact
  obtain ⟨z,zv,zt,zu,plus,minus⟩:=witness (min D t) (lt_min rd rt)
  let q:=j.symm (d.symm z)
  have eq0:j q=d.symm z:=j.apply_symm_apply _
  have pic:X q=(d.symm z:E3):=(jp q).symm.trans (congrArg Subtype.val eq0)
  have nz:=away z ((Set.ext_iff.mp target z).mp zt).1 (zu.trans_le (min_le_left ..))
  have far:max B C<‖X q‖:=by
    by_contra! bounded
    exact nz ⟨q,mem_closedBall_zero_iff.mpr bounded,eq0⟩
  have loc:d (j q)=z:=eq0 ▸ d.right_inv zt
  refine ⟨q,eq0 ▸ d.map_target zt,loc ▸ zv,loc ▸ zu.trans_le (min_le_right ..),
    (le_max_left ..).trans_lt far,by simpa only [pic] using plus,by simpa only [pic] using minus,?_⟩
  apply le_of_not_gt
  intro low
  rcases flat q ((le_max_right ..).trans far.le) low with left|right
  · exact (not_lt_of_ge plus) (pic ▸ left)
  · exact (not_lt_of_ge minus) (pic ▸ right)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_ideal_arcs_have_simultaneous_spatial_and_Gauss_excursions
