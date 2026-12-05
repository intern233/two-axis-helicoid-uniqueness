import TwoAxisHelicoid.PaperOriginalIdealAngularMaximumPrinciple
import TwoAxisHelicoid.PaperPhysicalConcentrationHasIdealAngularLabel
import TwoAxisHelicoid.PaperEveryNonzeroSingularityForcesPhysicalAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped ENNReal Topology ContDiff Manifold

/-- The unmarked physical concentration set satisfies the upper
two-plane maximum principle away from the collapsed origin for every
shrinking family of an original embedded minimal punctured torus. -/
theorem actual_total_area_concentration_two_plane_maximum_principle
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} (ap:∀i,0<a i)
    (shr:Tendsto a (l:Filter ℕ) (𝓝 0)) {x:E3}
    (xc:x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)) (xn:x≠0) :
    ¬HasStrictTwoPlaneMaximum (areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)) x := by
  let M:=s.image
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,rfl⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal hm
  obtain ⟨S,hS⟩:=geometric_unit_normal_has_induced_atlas hm normal
  let _:=S
  let _:=hS.1
  have ei:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,_,_,atlas,core,target,atR,_⟩:=
    paper_punctured_torus_round_end_chart s.modelTorus (j.symm.trans s.topologicalType)
  let T:=fun V:Set ℂ=>{q:s.carrier|j q∈d.source ∧ d (j q)∈V}
  let C:=areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)
  obtain ⟨u,_,cx⟩:=physical_concentration_has_round_chart_label s j jp d core target atR ap shr xn xc
  let Z:Set E3:={y|∀V∈𝓝 u,y∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)}
  have sub:Z⊆C:=by
    intro y hy U un
    apply tendsto_nhds_top_mono' ((hy univ univ_mem) U un)
    intro i
    exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) bot_le
  have no:=original_ideal_angular_concentration_two_plane_maximum_principle s (M:=M) rfl j jp normal hS d atlas core target atR ap shr u x cx xn
  rintro ⟨ρ,F,rp,sm,trace,strict⟩
  exact no ⟨ρ,F,rp,sm,trace,fun y hy ny=>strict y ⟨sub hy.1,hy.2⟩ ny⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_total_area_concentration_two_plane_maximum_principle
