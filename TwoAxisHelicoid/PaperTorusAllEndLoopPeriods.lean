import TwoAxisHelicoid.PaperPuncturedSquareAllLoopPeriods
import TwoAxisHelicoid.PaperLocalPrimitiveRectangleStokes
import TwoAxisHelicoid.PaperEndTopology
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology
noncomputable section

/-- The square representative is single valued and continuous everywhere
off the true compact torus generator spine. -/
theorem compact_spine_complement_lifts_to_punctured_square (L:PeriodPair):
    ∃ lift:C(↥(puncturedGeneratorCore L)ᶜ,SpinPuncturedSquare),
      ∀ x:↥(puncturedGeneratorCore L)ᶜ,puncturedSpinSquareProjection L (lift x)=x.1:=by
  let Q:=puncturedSpinSquareProjection L
  let U: Set (PuncturedPeriodTorus L):=(puncturedGeneratorCore L)ᶜ
  have qo:=puncturedSpinSquareProjection_isQuotientMap L
  have openU:IsOpen U:=(puncturedGeneratorCore_isCompact L).isClosed.isOpen_compl
  let r:=U.restrictPreimage Q
  have qr:IsQuotientMap r:=qo.restrictPreimage_isOpen openU
  have inj:Injective r:=by
    intro u v eq
    have e:Q u.1=Q v.1:=congrArg Subtype.val eq
    have hu:¬SpinSquarePerimeter u.1.1:=fun h=>u.2 (perpendicular_square_side_mem_core L u.1 h)
    apply Subtype.ext
    apply Subtype.ext
    exact spinSquareTorusMap_injective_off_perimeter L hu (congrArg Subtype.val e)
  have hh:IsHomeomorph r:=isHomeomorph_iff_isQuotientMap_injective.mpr ⟨qr,inj⟩
  let e:=hh.homeomorph
  refine ⟨⟨fun x=>(e.symm x).1,continuous_subtype_val.comp e.symm.continuous⟩,?_⟩
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply x)

/-- For ANY locally compatible additive primitive system on a raw
topological once-punctured torus, every continuous loop off the fixed
compact generator core has zero full complex period. -/
theorem all_end_loop_periods_zero_of_punctured_torus {M ι:Type*} [TopologicalSpace M]
    {L:PeriodPair} (m:M≃ₜPuncturedPeriodTorus L) (A:LocalComplexPrimitiveSystem M ι):
    let K:=m ⁻¹' puncturedGeneratorCore L
    IsCompact K ∧ ∀ (γ:C(ℝ,M)) (s t:ℝ),γ s=γ t→(∀ u,γ u∉K)→A.pathIncrement γ s t=0:=by
  let K:=m ⁻¹' puncturedGeneratorCore L
  have compact:IsCompact K:=m.isProperMap.isCompact_preimage (puncturedGeneratorCore_isCompact L)
  refine ⟨compact,?_⟩
  intro γ s t closed outside
  let P:C(SpinPuncturedSquare,PuncturedPeriodTorus L):=⟨puncturedSpinSquareProjection L,(puncturedSpinSquareProjection_isQuotientMap L).continuous⟩
  let f:C(PuncturedPeriodTorus L,M):=⟨m.symm,m.symm.continuous⟩
  let v:C(ℝ,↥(puncturedGeneratorCore L)ᶜ):=⟨fun u=>⟨m (γ u),outside u⟩,(m.continuous.comp γ.continuous).subtype_mk _⟩
  obtain ⟨lift,hl⟩:=compact_spine_complement_lifts_to_punctured_square L
  have vst:v s=v t:=Subtype.ext (congrArg m closed)
  have h:=punctured_square_all_loop_periods_zero L (A.comap f) (lift.comp v) (congrArg lift vst)
  change (A.comap f).pathIncrement (P.comp (lift.comp v)) s t=0 at h
  rw [A.comap_increment] at h
  have eq:f.comp (P.comp (lift.comp v))=γ:=by
    apply ContinuousMap.ext
    intro u
    change m.symm (puncturedSpinSquareProjection L (lift (v u)))=γ u
    rw [hl]
    exact m.symm_apply_apply (γ u)
  rwa [eq] at h

end
end TwoAxisHelicoid.Paper
