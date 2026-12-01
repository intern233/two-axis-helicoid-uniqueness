import TwoAxisHelicoid.PaperAxisComplementPlanar
import TwoAxisHelicoid.EmbeddingConnectedComponents

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function

theorem paper_axis_complement_compactification_image (s : PaperSurface)
    (γX γZ : ℝ → s.carrier)
    (lineX : ∀ t, s.position (γX t)=![t,0,0])
    (lineZ : ∀ t, s.position (γZ t)=![0,0,t]) :
    (s.topologicalCompactification ∘ OnePoint.some) '' s.axisComplement=
      (range (s.topologicalCompactification ∘ OnePoint.map γX ∘ onePointRealOrientationCircle.symm)∪
       range (s.topologicalCompactification ∘ OnePoint.map γZ ∘ onePointRealOrientationCircle.symm))ᶜ := by
  let T := s.topologicalCompactification
  have horizontal (p : s.carrier) : p∈range γX ↔ s.position p 1=0 ∧ s.position p 2=0 := by
    constructor
    · rintro ⟨t,rfl⟩
      rw [lineX]
      exact ⟨rfl,rfl⟩
    · rintro ⟨one,two⟩
      refine ⟨s.position p 0,s.closedEmbedding.injective ?_⟩
      rw [lineX]
      ext j
      fin_cases j <;> simp [one,two]
  have vertical (p : s.carrier) : p∈range γZ ↔ s.position p 0=0 ∧ s.position p 1=0 := by
    constructor
    · rintro ⟨t,rfl⟩
      rw [lineZ]
      exact ⟨rfl,rfl⟩
    · rintro ⟨zero,one⟩
      refine ⟨s.position p 2,s.closedEmbedding.injective ?_⟩
      rw [lineZ]
      ext j
      fin_cases j <;> simp [zero,one]
  have finite (p : s.carrier) : T (p : OnePoint s.carrier)∈
      (range (T ∘ OnePoint.map γX ∘ onePointRealOrientationCircle.symm)∪
       range (T ∘ OnePoint.map γZ ∘ onePointRealOrientationCircle.symm))ᶜ ↔ p∈s.axisComplement := by
    simp only [mem_compl_iff,mem_union,compactified_axis_circle_finite_membership,
      horizontal,vertical,not_or,PaperSurface.axisComplement,mem_ofPred_eq]
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (finite p).mpr hp
  · intro hq
    have ordinary : T.symm q∈range (OnePoint.some : s.carrier → OnePoint s.carrier) := by
      by_contra absent
      have infinite := OnePoint.notMem_range_coe_iff.mp absent
      apply hq
      left
      refine ⟨onePointRealOrientationCircle OnePoint.infty,?_⟩
      change T (OnePoint.map γX (onePointRealOrientationCircle.symm
        (onePointRealOrientationCircle OnePoint.infty)))=q
      rw [Homeomorph.symm_apply_apply]
      change T OnePoint.infty=q
      rw [← infinite,T.apply_symm_apply]
    obtain ⟨p,hp⟩ := ordinary
    have equal : T (p : OnePoint s.carrier)=q := (congrArg T hp).trans (T.apply_symm_apply q)
    exact ⟨p,(finite p).mp (equal.symm ▸ hq),equal⟩

theorem paper_axis_complement_component_compactification_image (s : PaperSurface)
    (γX γZ : ℝ → s.carrier)
    (lineX : ∀ t, s.position (γX t)=![t,0,0])
    (lineZ : ∀ t, s.position (γZ t)=![0,0,t])
    (p : s.carrier) (outside : p∈s.axisComplement) :
    (s.topologicalCompactification ∘ OnePoint.some) '' connectedComponentIn s.axisComplement p=
      connectedComponentIn
        (range (s.topologicalCompactification ∘ OnePoint.map γX ∘ onePointRealOrientationCircle.symm)∪
         range (s.topologicalCompactification ∘ OnePoint.map γZ ∘ onePointRealOrientationCircle.symm))ᶜ
        (s.topologicalCompactification (p : OnePoint s.carrier)) := by
  let j := s.topologicalCompactification ∘ OnePoint.some
  have embedded : IsEmbedding j := s.topologicalCompactification.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have image := paper_axis_complement_compactification_image s γX γZ lineX lineZ
  have preimage : j ⁻¹' (j '' s.axisComplement)=s.axisComplement := embedded.injective.preimage_image _
  have result := embedding_image_connectedComponentIn j embedded (j '' s.axisComplement)
    (image_subset_range _ _) p (mem_image_of_mem j outside)
  rw [preimage] at result
  rw [← image]
  exact result

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_complement_compactification_image
#print axioms TwoAxisHelicoid.Paper.paper_axis_complement_component_compactification_image
