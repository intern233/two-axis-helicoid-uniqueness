import TwoAxisHelicoid.AdditiveSquareLift

namespace TwoAxisHelicoid.Paper
open Set Topology

/-- Every additive germ covering admits a section away from the marked generator spine.
The spine is compact, including for a marking having no conformal compatibility. -/
theorem punctured_torus_additive_end_section {E A : Type*} [TopologicalSpace E] [AddCommGroup A]
    (L : PeriodPair) (p : E → PuncturedPeriodTorus L) (hp : IsCoveringMap p)
    (shift : A → C(E,E)) (pres : ∀ a x, p (shift a x)=p x)
    (comm : ∀ a b x, shift a (shift b x)=shift b (shift a x))
    (transit : ∀ x y, p x=p y → ∃ a, shift a x=y)
    (base : E) (hbase : p base=puncturedTorusCenter L) :
    ∃ S : C(↥((puncturedGeneratorCore L)ᶜ),E), ∀ z, p (S z)=z.1 := by
  obtain ⟨K,hK⟩ := punctured_square_additive_cover_lift L p hp shift pres comm transit base hbase
  let W := (puncturedGeneratorCore L)ᶜ
  let π := puncturedSpinSquareProjection L
  let q := W.restrictPreimage π
  have hq : IsQuotientMap q := (puncturedSpinSquareProjection_isQuotientMap L).restrictPreimage_isOpen
    (puncturedGeneratorCore_isCompact L).isClosed.isOpen_compl
  let k : π ⁻¹' W → E := fun z => K z.1
  have hf (x y : π ⁻¹' W) (h : q x=q y) : k x=k y := by
    have off : ¬SpinSquarePerimeter x.1.1 := fun hn => x.2 (perpendicular_square_side_mem_core L x.1 hn)
    have he : spinSquareTorusMap L x.1.1=spinSquareTorusMap L y.1.1 :=
      congrArg (fun t : W => t.1.1) h
    exact congrArg (fun z : SpinPuncturedSquare => K z) (Subtype.ext (spinSquareTorusMap_injective_off_perimeter L off he))
  refine ⟨⟨quotientFiberDescend q hq.surjective k,quotientFiberDescend_continuous hq k hf
    (K.continuous.comp continuous_subtype_val)⟩,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := hq.surjective z
  change p (quotientFiberDescend q hq.surjective k (q x))=_
  rw [quotientFiberDescend_apply _ _ k hf]
  exact hK x.1

end TwoAxisHelicoid.Paper
