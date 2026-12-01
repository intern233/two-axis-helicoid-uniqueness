import TwoAxisHelicoid.PaperCompactifiedSchwarz
import TwoAxisHelicoid.PaperRhombicMarkingIncidence

/-! The literal actual-surface axis images and origin of6.1(3), for
any marking with the prescribed two reflection identities. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1600000

theorem paper_actual_marked_axes {M : Set E3} (h0 : (0:E3)∈M)
    (f g : M ≃ₜ M)
    (moveF : ∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3)))
    (moveG : ∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3)))
    {t : ℝ} (ht : 0<t) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
    (zero : J OnePoint.infty=0)
    (refl : ∀ q,J (f.onePointCongr q)=rhombicHorizontalReflection ht (J q))
    (reflQ : ∀ q,J (g.onePointCongr q)=rhombicVerticalReflection ht (J q)) :
    (∀ q,J (g.onePointCongr (f.onePointCongr q))= -J q) ∧
      J ((⟨0,h0⟩:M):OnePoint M)=periodTorusProjection (rhombicPeriodPair t ht) 1 ∧
      J '' ((OnePoint.some : M → OnePoint M) '' {x : M | (x:E3)∈x1Axis})=
        (range fun r : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (r:ℂ))\{0} ∧
      J '' ((OnePoint.some : M → OnePoint M) '' {x : M | (x:E3)∈x3Axis})=
        (range fun r : ℝ => periodTorusProjection (rhombicPeriodPair t ht) (I*r))\{0} := by
  have fixedF (x : M) : f x=x ↔ (x:E3)∈x1Axis := by
    rw [← paper_coordinate_horizontal_fixed,← moveF]
    exact ⟨congrArg (fun y : M => WithLp.ofLp (y:E3)),fun h => Subtype.ext (congrArg coordinateToEuclidean h)⟩
  have fixedG (x : M) : g x=x ↔ (x:E3)∈x3Axis := by
    rw [← paper_coordinate_vertical_fixed,← moveG]
    exact ⟨congrArg (fun y : M => WithLp.ofLp (y:E3)),fun h => Subtype.ext (congrArg coordinateToEuclidean h)⟩
  have fixed (h : M ≃ₜ M) (A : Set E3) (hf : ∀ x : M,h x=x ↔ (x:E3)∈A) (q : OnePoint M) :
      h.onePointCongr q=q ↔ q=OnePoint.infty ∨ q∈(OnePoint.some : M → OnePoint M) '' {x : M | (x:E3)∈A} := by
    rw [paper_onePoint_reflection_fixed h A hf]
    constructor
    · rintro (h | ⟨x,e,hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x,hx,e.symm⟩
    · rintro (h | ⟨x,hx,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x,e.symm,hx⟩
  apply paper_rhombic_marking_incidence OnePoint.infty ((⟨0,h0⟩:M):OnePoint M)
    ((OnePoint.some : M → OnePoint M) '' {x : M | (x:E3)∈x1Axis})
    ((OnePoint.some : M → OnePoint M) '' {x : M | (x:E3)∈x3Axis})
    f.onePointCongr g.onePointCongr ht J zero
    (by rintro ⟨x,_,bad⟩;exact OnePoint.coe_ne_infty x bad)
    (by rintro ⟨x,_,bad⟩;exact OnePoint.coe_ne_infty x bad)
    ⟨⟨⟨0,h0⟩,⟨0,by ext j;fin_cases j <;> rfl⟩,rfl⟩,
      ⟨⟨0,h0⟩,⟨0,by ext j;fin_cases j <;> rfl⟩,rfl⟩⟩
    (fixed f x1Axis fixedF) (fixed g x3Axis fixedG) refl reflQ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_actual_marked_axes
