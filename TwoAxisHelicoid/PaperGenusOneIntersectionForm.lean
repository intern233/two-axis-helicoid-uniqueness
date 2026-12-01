import TwoAxisHelicoid.PaperGenusOneIntersection
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! The marking-independent, alternating nondegenerate bilinear form on
actual singular H₁ of any space homeomorphic to a torus. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped Topology
set_option maxHeartbeats 1400000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def markedGenusOneIntersectionBilinear (L : PeriodPair) (h : X ≃ₜ PeriodTorus L) :
    LinearMap.BilinForm (ZMod 2) (geometricSingularH1 X) :=
  (torusSingularIntersectionBilinear L).comp
    (geometricHomeomorphSingularH1Equiv h).toLinearMap
    (geometricHomeomorphSingularH1Equiv h).toLinearMap

theorem markedGenusOneIntersectionBilinear_apply (L : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (a b : geometricSingularH1 X) :
    markedGenusOneIntersectionBilinear L h a b=markedGenusOneIntersection L h a b := rfl

theorem markedGenusOneIntersectionBilinear_independent (L K : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (k : X ≃ₜ PeriodTorus K) :
    markedGenusOneIntersectionBilinear L h=markedGenusOneIntersectionBilinear K k := by
  ext a b
  exact markedGenusOneIntersection_independent L K h k a b

theorem markedGenusOneIntersectionBilinear_symmetric (L : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (a b : geometricSingularH1 X) :
    markedGenusOneIntersectionBilinear L h a b=markedGenusOneIntersectionBilinear L h b a :=
  torusSingularIntersectionBilinear_symmetric L _ _

theorem markedGenusOneIntersectionBilinear_alternating (L : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (a : geometricSingularH1 X) :
    markedGenusOneIntersectionBilinear L h a a=0 :=
  torusSingularIntersectionBilinear_alternating L _

theorem markedGenusOneIntersectionBilinear_nondegenerate (L : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (a : geometricSingularH1 X)
    (ha : ∀ b,markedGenusOneIntersectionBilinear L h a b=0) : a=0 := by
  apply (geometricHomeomorphSingularH1Equiv h).map_eq_zero_iff.mp
  apply torusSingularIntersectionBilinear_nondegenerate L
  intro b
  have hb := ha ((geometricHomeomorphSingularH1Equiv h).symm b)
  change torusSingularIntersectionBilinear L (geometricHomeomorphSingularH1Equiv h a)
    ((geometricHomeomorphSingularH1Equiv h) ((geometricHomeomorphSingularH1Equiv h).symm b))=0 at hb
  simpa only [LinearEquiv.apply_symm_apply] using hb

theorem markedGenusOneIntersectionBilinear_homeomorph (L K : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (k : Y ≃ₜ PeriodTorus K) (e : X ≃ₜ Y)
    (a b : geometricSingularH1 X) :
    markedGenusOneIntersectionBilinear K k
      (geometricHomeomorphSingularH1Equiv e a) (geometricHomeomorphSingularH1Equiv e b)=
        markedGenusOneIntersectionBilinear L h a b := by
  let E := (geometricHomeomorphSingularH1Equiv h).symm.trans
    ((geometricHomeomorphSingularH1Equiv e).trans (geometricHomeomorphSingularH1Equiv k))
  have hp := torusHomologyIntersection_linearEquiv L K E
    (geometricHomeomorphSingularH1Equiv h a) (geometricHomeomorphSingularH1Equiv h b)
  change torusHomologyIntersectionCoordinates K
    (geometricHomeomorphSingularH1Equiv k (geometricHomeomorphSingularH1Equiv e a))
    (geometricHomeomorphSingularH1Equiv k (geometricHomeomorphSingularH1Equiv e b))=
    torusHomologyIntersectionCoordinates L
      (geometricHomeomorphSingularH1Equiv h a) (geometricHomeomorphSingularH1Equiv h b)
  simpa only [E,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.markedGenusOneIntersectionBilinear_independent
#print axioms TwoAxisHelicoid.Paper.markedGenusOneIntersectionBilinear_nondegenerate
#print axioms TwoAxisHelicoid.Paper.markedGenusOneIntersectionBilinear_homeomorph
