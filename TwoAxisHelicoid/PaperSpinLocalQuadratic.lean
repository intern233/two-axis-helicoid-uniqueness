import TwoAxisHelicoid.PaperSpinLocalLifting
import TwoAxisHelicoid.PaperIntrinsicTorusSpin
import TwoAxisHelicoid.PaperSpinPositiveFieldExistence

/-! Neighborhood invariance of the genuine-H₁ quadratic value for actual
complex spin lines, proved using the literal positive-field winding formula. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E F : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L) (hν : Continuous ν)
  (hμbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hνbase : ∀ v : Bundle.TotalSpace ℂ F,(ν v).1=v.1)
  (hμhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hνhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : F b),
    (show ℂ →L[ℂ] ℂ from (ν ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (ν ⟨b,v⟩).2))
  (hμsurj : Function.Surjective μ) (hνsurj : Function.Surjective ν)

theorem actualSpinQuadratic_local_isomorphism
    (U : Set (PeriodTorus L))
    (K : {v : Bundle.TotalSpace ℂ E // v.1∈U} ≃ₜ {v : Bundle.TotalSpace ℂ F // v.1∈U})
    (hKbase : ∀ v,(K v).1.1=v.1.1) (hKμ : ∀ v,ν (K v).1=μ v.1)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (η : L.lattice)
    (hperiod : ∀ t,γ (t+1)=γ t+η.1) (hregular : ∀ t,deriv γ t≠0)
    (u : OrientationCircle → PeriodTorus L) (hu : IsEmbedding u)
    (hprojection : ∀ t,periodTorusProjection L (γ t)=u (t : OrientationCircle))
    (hU : ∀ s : unitInterval,periodTorusProjection L (γ s.1)∈U)
    (w : C(unitInterval,Circle)) (hw : w 1=w 0)
    (hpositive : HasClosedSpinDirectionLift L E μ
      (periodicPlaneCurveLoop L γ hγ.continuous η hperiod) w) :
    actualSpinQuadratic L E μ hμ hμbase hμhom hμsurj
      (torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous η hperiod))=
    actualSpinQuadratic L F ν hν hνbase hνhom hνsurj
      (torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous η hperiod)) := by
  have hp := localSpinIsomorphism_positiveDirectionLift L E F μ ν U K hKbase hKμ
    (periodicPlaneCurveLoop L γ hγ.continuous η hperiod) w hU hpositive
  rw [actualSpinQuadratic_winding L E μ hμ hμbase hμhom hμsurj
      γ hγ η hperiod hregular u hu hprojection w hw hpositive,
    actualSpinQuadratic_winding L F ν hν hνbase hνhom hνsurj
      γ hγ η hperiod hregular u hu hprojection w hw hp]

theorem actualSpinQuadratic_local_isomorphism_without_lift_input
    (U : Set (PeriodTorus L))
    (K : {v : Bundle.TotalSpace ℂ E // v.1∈U} ≃ₜ {v : Bundle.TotalSpace ℂ F // v.1∈U})
    (hKbase : ∀ v,(K v).1.1=v.1.1) (hKμ : ∀ v,ν (K v).1=μ v.1)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (η : L.lattice)
    (hperiod : ∀ t,γ (t+1)=γ t+η.1) (hregular : ∀ t,deriv γ t≠0)
    (u : OrientationCircle → PeriodTorus L) (hu : IsEmbedding u)
    (hprojection : ∀ t,periodTorusProjection L (γ t)=u (t : OrientationCircle))
    (hU : ∀ s : unitInterval,periodTorusProjection L (γ s.1)∈U)
 :
    actualSpinQuadratic L E μ hμ hμbase hμhom hμsurj
      (torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous η hperiod))=
    actualSpinQuadratic L F ν hν hνbase hνhom hνsurj
      (torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous η hperiod)) := by
  obtain ⟨w,hw,hp⟩ := actualSpin_exists_positive_direction L E μ hμ hμbase hμhom hμsurj
    (γ 0) (periodicPlaneCurveLoop L γ hγ.continuous η hperiod)
  exact actualSpinQuadratic_local_isomorphism L E F μ hμ ν hν hμbase hνbase
    hμhom hνhom hμsurj hνsurj U K hKbase hKμ γ hγ η hperiod hregular u hu hprojection hU w hw hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_local_isomorphism

#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_local_isomorphism_without_lift_input
