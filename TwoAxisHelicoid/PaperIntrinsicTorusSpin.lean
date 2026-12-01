import TwoAxisHelicoid.PaperSpinQuadraticTransport
import TwoAxisHelicoid.PaperTorusEmbeddedRepresentatives

/-! A quadratic function defined from an arbitrary actual complex spin line
on the genuine quotient torus. Every model used in its construction has the
same character; its value is the paper's literal winding formula, and its
normalized Gauss sum is the parity of its actual analytic section space.
The general-surface geometric intersection theorem is a separate result. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators Classical
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hsurj : Function.Surjective μ)

def actualSpinCharacter : L.lattice →+ ZMod 2 :=
  (torus_spin_line_model_exists L E μ hμ hbase hhom hsurj).choose

def actualSpinModel :
    (analyticMultiplierBundleCore L (actualSpinCharacter L E μ hμ hbase hhom hsurj)).TotalSpace ≃ₜ
      Bundle.TotalSpace ℂ E :=
  (torus_spin_line_model_exists L E μ hμ hbase hhom hsurj).choose_spec.choose

theorem actualSpinModel_linear :
    ∀ b,∃ g : (analyticMultiplierBundleCore L (actualSpinCharacter L E μ hμ hbase hhom hsurj)).Fiber b ≃ₗ[ℂ] E b,
      ∀ v,actualSpinModel L E μ hμ hbase hhom hsurj ⟨b,v⟩=⟨b,g v⟩ :=
  (torus_spin_line_model_exists L E μ hμ hbase hhom hsurj).choose_spec.choose_spec.1

theorem actualSpinModel_square : ∀ v,
    μ (actualSpinModel L E μ hμ hbase hhom hsurj v)=
      multiplierSpinCotangentMap L (actualSpinCharacter L E μ hμ hbase hhom hsurj) v :=
  (torus_spin_line_model_exists L E μ hμ hbase hhom hsurj).choose_spec.choose_spec.2

def actualSpinQuadratic (a : torusSingularH1 L) : ZMod 2 :=
  torusHomologySpinQuadratic L (actualSpinCharacter L E μ hμ hbase hhom hsurj) a

def actualSpinArf : ℝ :=
  (Real.sqrt (Fintype.card (torusSingularH1 L)))⁻¹ *
    ∑ a : torusSingularH1 L,(-1:ℝ)^(actualSpinQuadratic L E μ hμ hbase hhom hsurj a).val

theorem actualSpinArf_eq_model :
    actualSpinArf L E μ hμ hbase hhom hsurj=
      torusHomologySpinArf L (actualSpinCharacter L E μ hμ hbase hhom hsurj) := rfl

def actualSpinH0 : Submodule ℂ (∀ b,E b) :=
  spinTransportH0 L (actualSpinCharacter L E μ hμ hbase hhom hsurj) E
    (actualSpinModel L E μ hμ hbase hhom hsurj)
    (actualSpinModel_linear L E μ hμ hbase hhom hsurj)

theorem actualSpinQuadratic_model_independent (χ : L.lattice →+ ZMod 2)
    (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
    (hμG : ∀ v,μ (G v)=multiplierSpinCotangentMap L χ v) :
    actualSpinQuadratic L E μ hμ hbase hhom hsurj=torusHomologySpinQuadratic L χ := by
  have he := spinModel_character_unique L E
    (actualSpinCharacter L E μ hμ hbase hhom hsurj)
    (actualSpinModel L E μ hμ hbase hhom hsurj) μ
    (actualSpinModel_square L E μ hμ hbase hhom hsurj) χ G hμG
  funext a
  change torusHomologySpinQuadratic L (actualSpinCharacter L E μ hμ hbase hhom hsurj) a=_
  rw [he]

theorem actualSpinQuadratic_winding
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (ν : L.lattice)
    (hperiod : ∀ t,γ (t+1)=γ t+ν.1) (hregular : ∀ t,deriv γ t≠0)
    (u : OrientationCircle → PeriodTorus L) (hu : IsEmbedding u)
    (hprojection : ∀ t,periodTorusProjection L (γ t)=u (t : OrientationCircle))
    (w : C(unitInterval,Circle)) (hw : w 1=w 0)
    (hpositive : HasClosedSpinDirectionLift L E μ
      (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod) w) :
    actualSpinQuadratic L E μ hμ hbase hhom hsurj (torusLoopHomologyClass L
      (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod))=
        (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
          (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ hperiod hregular) hw) : ZMod 2)+1 := by
  exact (spinModel_embedded_winding_quadratic L E
    (actualSpinCharacter L E μ hμ hbase hhom hsurj)
    (actualSpinModel L E μ hμ hbase hhom hsurj)
    (actualSpinModel_linear L E μ hμ hbase hhom hsurj) μ
    (actualSpinModel_square L E μ hμ hbase hhom hsurj)
    γ hγ ν hperiod hregular u hu hprojection w hw hpositive).symm

theorem actualSpinArf_eq_holomorphic_sections :
    actualSpinArf L E μ hμ hbase hhom hsurj=
      (-1:ℝ)^(Module.finrank ℂ (actualSpinH0 L E μ hμ hbase hhom hsurj)) :=
  spinModel_arf_eq_actual_sections L E (actualSpinCharacter L E μ hμ hbase hhom hsurj)
    (actualSpinModel L E μ hμ hbase hhom hsurj)
    (actualSpinModel_linear L E μ hμ hbase hhom hsurj)

theorem actualSpinArf_basis (B : Module.Basis (Fin 2) (ZMod 2) (torusSingularH1 L)) :
    actualSpinArf L E μ hμ hbase hhom hsurj= -1 ↔
      actualSpinQuadratic L E μ hμ hbase hhom hsurj (B 0)=1 ∧
      actualSpinQuadratic L E μ hμ hbase hhom hsurj (B 1)=1 :=
  torusHomologySpinArf_basis L (actualSpinCharacter L E μ hμ hbase hhom hsurj) B

theorem actualSpinH0_mem_iff (S : ∀ b,E b) :
    let _ := ((actualSpinModel L E μ hμ hbase hhom hsurj).chartedSpace :
      ChartedSpace (ModelProd ℂ ℂ) (Bundle.TotalSpace ℂ E))
    S∈actualSpinH0 L E μ hμ hbase hhom hsurj ↔
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b,S b⟩ : Bundle.TotalSpace ℂ E)) :=
  spinTransportH0_mem_iff L (actualSpinCharacter L E μ hμ hbase hhom hsurj) E
    (actualSpinModel L E μ hμ hbase hhom hsurj)
    (actualSpinModel_linear L E μ hμ hbase hhom hsurj) S

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_model_independent
#print axioms TwoAxisHelicoid.Paper.actualSpinQuadratic_winding
#print axioms TwoAxisHelicoid.Paper.actualSpinArf_eq_holomorphic_sections
#print axioms TwoAxisHelicoid.Paper.actualSpinArf_basis
#print axioms TwoAxisHelicoid.Paper.actualSpinH0_mem_iff
