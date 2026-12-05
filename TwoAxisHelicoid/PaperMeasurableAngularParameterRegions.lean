import TwoAxisHelicoid.PaperActualAngularAreaInIdealParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology MeasureTheory
theorem measurable_angular_physical_parameter_region {X:ℂ→E3} {A V:Set ℂ} {K:Set E3}
    (op:IsOpen A) (cont:ContinuousOn X A) (mv:MeasurableSet V) (mk:MeasurableSet K):
    MeasurableSet {z:ℂ|(z∈A ∧ z∈V) ∧ X z∈K}:=by
  let B:Set A:={w|w.val∈V ∧ X w.val∈K}
  have me:MeasurableSet B:=(mv.preimage continuous_subtype_val.measurable).inter
    (mk.preimage (continuousOn_iff_continuous_domRestrict.mp cont).measurable)
  have eq:{z:ℂ|(z∈A ∧ z∈V) ∧ X z∈K}=Subtype.val '' B:=by
    ext z
    constructor
    · rintro ⟨⟨az,vz⟩,kz⟩;exact ⟨⟨z,az⟩,⟨vz,kz⟩,rfl⟩
    · rintro ⟨w,⟨vw,kw⟩,rfl⟩;exact ⟨⟨w.property,vw⟩,kw⟩
  rw [eq]
  exact op.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr me
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.measurable_angular_physical_parameter_region
