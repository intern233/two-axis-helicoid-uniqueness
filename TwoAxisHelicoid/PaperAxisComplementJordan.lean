import TwoAxisHelicoid.PaperAxisComplementCompactification
import TwoAxisHelicoid.TorusCurveComplementJordan

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function Metric

/-- Before any end theorem, each genuine component after removing the two
actual complete axes has an actual plane embedding which contains the
closed Jordan disk of every Jordan curve in its image. No assertion that
there are exactly two components or that all loops contract is substituted
for this precise conclusion. -/
theorem paper_two_axis_component_plane_jordan_filling (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position)
    (p : s.carrier) (outside : p∈s.axisComplement) :
    ∃ F : connectedComponentIn s.axisComplement p → ℂ, IsOpenEmbedding F ∧
      (∀ q, periodTorusProjection s.modelTorus (F q)=s.topologicalCompactification (q.1 : OnePoint s.carrier)) ∧
      ∀ γ : sphere (0 : ℂ) 1 → ℂ, IsEmbedding γ → range γ⊆range F →
        ∃ H : ℂ ≃ₜ ℂ, H '' range γ=sphere (0 : ℂ) 1 ∧
          H.symm '' closedBall (0 : ℂ) 1⊆range F := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  let : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  let : LocallyPathConnectedSpace (PeriodTorus s.modelTorus) := Quotient.locallyPathConnectedSpace
  obtain ⟨γX,γZ,ξX,ξZ,c,w,cγX,cγZ,lineX,lineZ,cX,cZ,pX,pZ,_,_,stepX,stepZ,independent⟩ :=
    paper_two_axes_independent_topological_periods s horizontal vertical
  let T := s.topologicalCompactification
  let uX : C(OrientationCircle,PeriodTorus s.modelTorus) :=
    ⟨T ∘ OnePoint.map γX ∘ onePointRealOrientationCircle.symm,T.continuous.comp
      ((closed_embedding_onePoint_map cγX).continuous.comp onePointRealOrientationCircle.symm.continuous)⟩
  let uZ : C(OrientationCircle,PeriodTorus s.modelTorus) :=
    ⟨T ∘ OnePoint.map γZ ∘ onePointRealOrientationCircle.symm,T.continuous.comp
      ((closed_embedding_onePoint_map cγZ).continuous.comp onePointRealOrientationCircle.symm.continuous)⟩
  let C := (range uX∪range uZ)ᶜ
  let U := connectedComponentIn s.axisComplement p
  let V := connectedComponentIn C (T (p : OnePoint s.carrier))
  let j : s.carrier → PeriodTorus s.modelTorus := T ∘ OnePoint.some
  have imageAll : j '' s.axisComplement=C := paper_axis_complement_compactification_image s γX γZ lineX lineZ
  have imageComponent : j '' U=V :=
    paper_axis_complement_component_compactification_image s γX γZ lineX lineZ p outside
  have baseOutside : T (p : OnePoint s.carrier)∈C := imageAll ▸ mem_image_of_mem j outside
  obtain ⟨F,embeddingF,projection,filling⟩ := torus_two_curve_component_plane_lift_jordan_filling
    s.modelTorus uX uZ ξX ξZ cX cZ pX pZ c w stepX stepZ independent
    (T (p : OnePoint s.carrier)) baseOutside
  let k : U → V := fun q => ⟨j q.1,imageComponent ▸ mem_image_of_mem j q.2⟩
  have openU : IsOpen U := s.axisComplement_isOpen.connectedComponentIn
  have openC : IsOpen C := ((isCompact_range uX.continuous).isClosed.union
    (isCompact_range uZ.continuous).isClosed).isOpen_compl
  have openV : IsOpen V := openC.connectedComponentIn
  have embeddingJ : IsOpenEmbedding j := T.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have embeddingK : IsOpenEmbedding k := by
    apply openV.isOpenEmbedding_subtypeVal.of_comp
    exact embeddingJ.comp openU.isOpenEmbedding_subtypeVal
  have onto : Surjective k := by
    intro q
    have hq : q.1∈j '' U := by simpa only [imageComponent] using q.2
    obtain ⟨x,hx,equal⟩ := hq
    exact ⟨⟨x,hx⟩,Subtype.ext equal⟩
  have rangeEqual : range (F ∘ k)=range F := by rw [range_comp,onto.range_eq,image_univ]
  refine ⟨F ∘ k,embeddingF.comp embeddingK,fun q => projection (k q),?_⟩
  intro γ simple inside
  rw [rangeEqual] at inside ⊢
  exact filling γ simple inside

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_component_plane_jordan_filling
