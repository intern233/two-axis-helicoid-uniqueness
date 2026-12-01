import TwoAxisHelicoid.PaperSpinAnalyticTransport
import TwoAxisHelicoid.PaperTorusCurveQuadratic
import TwoAxisHelicoid.PaperTorusArfSections
import TwoAxisHelicoid.PaperSpinHolomorphicSections

/-! Intrinsic positive-direction lifts in an arbitrary actual torus spin
line are transported by the genuine μ-preserving bundle homeomorphism.
The winding formula therefore computes the singular-H₁ quadratic function
for the given line, not merely for a label or abstract replacement bundle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable (L : PeriodPair)
variable (E : PeriodTorus L → Type*)
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]

def HasClosedSpinDirectionLift (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
    (γ : unitInterval → PeriodTorus L) (w : unitInterval → Circle) : Prop :=
  ∃ g : C(unitInterval,Bundle.TotalSpace ℂ E),
    (fun s => (g s).1)=γ ∧ g 1=g 0 ∧
    ∀ s,∃ r : ℝ,0<r ∧ (show ℂ →L[ℂ] ℂ from (μ (g s)).2) (w s : ℂ)=(r:ℂ)

variable (χ : L.lattice →+ ZMod 2)
variable (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
variable (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
  ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩)
variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
variable (hμG : ∀ v,μ (G v)=multiplierSpinCotangentMap L χ v)

include hG in
theorem spinModel_base (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (G v).1=v.1 := by
  obtain ⟨g,hg⟩ := hG v.1
  exact congrArg Bundle.TotalSpace.proj (hg v.2)

include hG in
theorem spinModel_symm_base (v : Bundle.TotalSpace ℂ E) : (G.symm v).1=v.1 := by
  have h := spinModel_base L E χ G hG (G.symm v)
  rw [G.apply_symm_apply] at h
  exact h.symm

include hG hμG in
theorem spinModel_positiveDirectionLift_iff
    (γ : unitInterval → PeriodTorus L) (w : unitInterval → Circle) :
    HasClosedSpinDirectionLift L E μ γ w ↔ HasClosedPositiveDirectionLift L χ γ w := by
  constructor
  · rintro ⟨g,hg,hgc,hpos⟩
    let f : C(unitInterval,(analyticMultiplierBundleCore L χ).TotalSpace) :=
      ⟨G.symm ∘ g,G.symm.continuous.comp g.continuous⟩
    refine ⟨f,?_,congrArg G.symm hgc,?_⟩
    · funext s
      exact (spinModel_symm_base L E χ G hG (g s)).trans (congrFun hg s)
    · intro s
      obtain ⟨r,hr,he⟩ := hpos s
      refine ⟨r,hr,?_⟩
      change (show ℂ →L[ℂ] ℂ from (multiplierSpinCotangentMap L χ (G.symm (g s))).2) (w s : ℂ)=(r:ℂ)
      rw [← hμG,G.apply_symm_apply]
      exact he
  · rintro ⟨g,hg,hgc,hpos⟩
    let f : C(unitInterval,Bundle.TotalSpace ℂ E) := ⟨G ∘ g,G.continuous.comp g.continuous⟩
    refine ⟨f,?_,congrArg G hgc,?_⟩
    · funext s
      exact (spinModel_base L E χ G hG (g s)).trans (congrFun hg s)
    · intro s
      obtain ⟨r,hr,he⟩ := hpos s
      refine ⟨r,hr,?_⟩
      change (show ℂ →L[ℂ] ℂ from (μ (G (g s))).2) (w s : ℂ)=(r:ℂ)
      rw [hμG]
      exact he

include hG hμG in
/-- For any actual spin line, every embedded regular representative and
every genuine positive lifting field give the same function of singular H₁. -/
theorem spinModel_embedded_winding_quadratic
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (ν : L.lattice)
    (hperiod : ∀ t,γ (t+1)=γ t+ν.1) (hregular : ∀ t,deriv γ t≠0)
    (u : OrientationCircle → PeriodTorus L) (hu : IsEmbedding u)
    (hprojection : ∀ t,periodTorusProjection L (γ t)=u (t : OrientationCircle))
    (w : C(unitInterval,Circle)) (hw : w 1=w 0)
    (hpositive : HasClosedSpinDirectionLift L E μ
      (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod) w) :
    (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
      (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ hperiod hregular) hw) : ZMod 2)+1=
      torusHomologySpinQuadratic L χ (torusLoopHomologyClass L
        (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod)) := by
  apply embedded_torus_curve_winding_quadratic L χ γ hγ ν hperiod hregular u hu hprojection w hw
  exact (spinModel_positiveDirectionLift_iff L E χ G hG μ hμG _ w).mp hpositive

/-- The normalized genuine-H₁ Gauss sum equals the parity of the actual
holomorphic sections of this given line in the constructed analytic atlas. -/
theorem spinModel_arf_eq_actual_sections :
    torusHomologySpinArf L χ=(-1:ℝ)^(Module.finrank ℂ (spinTransportH0 L χ E G hG)) := by
  rw [spinTransportH0_finrank,torusHomologySpinArf_eq_character]
  by_cases h : χ=0 <;> simp [h]

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] in
include hμG in
/-- The character, hence the quadratic function and its Gauss sum, is
independent of every choice in the classification of the actual given line. -/
theorem spinModel_character_unique
    (ψ : L.lattice →+ ZMod 2)
    (K : (analyticMultiplierBundleCore L ψ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
    (hμK : ∀ v,μ (K v)=multiplierSpinCotangentMap L ψ v) : χ=ψ := by
  apply (multiplier_square_homeomorphism_iff_character L χ ψ).mp
  refine ⟨G.trans K.symm,?_⟩
  intro v
  change multiplierSpinCotangentMap L ψ (K.symm (G v))=multiplierSpinCotangentMap L χ v
  rw [← hμK,K.apply_symm_apply,hμG]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModel_positiveDirectionLift_iff
#print axioms TwoAxisHelicoid.Paper.spinModel_embedded_winding_quadratic
#print axioms TwoAxisHelicoid.Paper.spinModel_arf_eq_actual_sections

#print axioms TwoAxisHelicoid.Paper.spinModel_character_unique
