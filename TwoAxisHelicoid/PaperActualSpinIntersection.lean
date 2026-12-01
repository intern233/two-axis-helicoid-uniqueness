import TwoAxisHelicoid.PaperIntrinsicTorusSpin
import TwoAxisHelicoid.PaperTorusDisjointHomology

/-! The quadratic refinement of an actual spin line is additive for
actual disjoint continuous circles, through their genuine singular classes. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology
set_option maxHeartbeats 1500000
variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hsurj : Function.Surjective μ)

theorem actualSpinQuadratic_polar (a b : torusSingularH1 L) :
    actualSpinQuadratic L E μ hμ hbase hhom hsurj (a+b)=
      actualSpinQuadratic L E μ hμ hbase hhom hsurj a+
      actualSpinQuadratic L E μ hμ hbase hhom hsurj b+
      torusHomologyIntersectionCoordinates L a b :=
  torusHomologySpinQuadratic_polar L (actualSpinCharacter L E μ hμ hbase hhom hsurj) a b

theorem actualSpinQuadratic_disjoint_add
    (u v : C(OrientationCircle,PeriodTorus L)) (hd : Disjoint (range u) (range v)) :
    actualSpinQuadratic L E μ hμ hbase hhom hsurj
      (torusCircleHomologyClass L u+torusCircleHomologyClass L v)=
        actualSpinQuadratic L E μ hμ hbase hhom hsurj (torusCircleHomologyClass L u)+
        actualSpinQuadratic L E μ hμ hbase hhom hsurj (torusCircleHomologyClass L v) := by
  rw [actualSpinQuadratic_polar,disjoint_torus_circles_homology_pairing_zero L u v hd,add_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_polar
#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_disjoint_add
