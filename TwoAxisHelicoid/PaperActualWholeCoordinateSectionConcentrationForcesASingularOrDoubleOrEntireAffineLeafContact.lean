import TwoAxisHelicoid.PaperAllHighCartesianSectionsOfTheOriginalSurfaceAreProperAndHaveNoCompactComponents
import TwoAxisHelicoid.PaperEveryRegularSingleSheetOfWholePhysicalComponentConcentrationHasAnEntireAffineHeightLeaf
import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- On every prescribed raw blowdown a concentration of distinct whole
high Cartesian sections lies in the actual support. It is singular,
has true double sheets, or its entire leaf is in the indicated physical
coordinate plane. No normal graph or limit multiplicity is assumed. -/
theorem high_whole_cartesian_component_concentration_is_singular_or_double_or_on_an_entire_constant_height_leaf
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)(k:Fin 3):
    ∃D:ℝ,∀c:ℝ,D < |c| →let T:={p:M|(p:E3) k=c}
    ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L),(l:Filter ℕ)≤atTop→
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)→
    (∀y∈L,∀V∈𝓝 y,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)→
    (∀y∉L,∃V∈𝓝 y,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)→
    ∀x:E3,(∀U∈𝓝 x,Tendsto (fun i=>(connectedComponent '' {p:T|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈U}).ncard) (l:Filter ℕ) atTop)→
      x∈L ∧ (x∈S ∨ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x ∨
        ∀y∈A.leaf x,y k=x k):=by
  obtain ⟨D,levels⟩:=every_sufficiently_high_original_cartesian_level_is_proper_with_no_compact_component ⟨s,hs⟩ k
  refine ⟨D,?_⟩
  intro c high T a l S L A finer reg hits outside x many
  obtain ⟨proper,free⟩:=levels c high
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have pos(q:s.carrier):(j q:E3)=X q:=rfl
  have supports:x∈L:=by
    by_contra missing
    obtain ⟨V,vn,miss⟩:=outside x missing
    obtain ⟨i,absent,large⟩:=((miss.filter_mono finer).and ((many V vn).eventually_gt_atTop 0)).exists
    have empty:{p:T|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈V}=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have eq:X (j.symm p.val)=(p.val:E3):=(pos _).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
      apply absent (j.symm p.val)
      change a i • X (j.symm p.val)∈V
      rw [eq];exact hp.2
    simp [empty] at large
  refine ⟨supports,?_⟩
  by_cases sx:x∈S
  · exact Or.inl sx
  right
  by_cases dbl:HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x
  · exact Or.inl dbl
  right
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let H:E3→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin 3=>ℝ) k
  exact A.a_regular_single_sheet_with_diverging_whole_level_multiplicity_has_an_entire_constant_height_leaf finer ⟨supports,sx⟩ _ nc un orth dbl (reg x sx) hits outside H j (Subtype.val:M→E3) c pos proper free many
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.high_whole_cartesian_component_concentration_is_singular_or_double_or_on_an_entire_constant_height_leaf
