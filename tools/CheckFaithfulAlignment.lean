import TwoAxisHelicoid.PaperSections1to4Alignment
import TwoAxisHelicoid.PaperSections9to12Alignment
import TwoAxisHelicoid.PaperProposition46
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks for the faithful Sections 1–4 and Sections 9–12
alignment theorems (`PaperClaim33`, `PaperProposition46`, `PaperSections1to4Alignment`,
`PaperSections9to12Alignment`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

private def expectedLemma32Part1 : Prop :=
  ∀ {M H : Set E3}, HasC1GraphEnd M H →
    ∀ (U' : E3 ≃ᵢ E3) {p' : ℝ}, p' ≠ 0 → H = U' '' helicoidSurface p' →
      HasC1GraphEndOverStandard (U'.symm '' M) p'

private def expectedLemma32Part2 : Prop :=
  ∀ {M H Z : Set E3} {c : ℝ}, 0 < c → ∀ (U : E3 ≃ᵢ E3),
    HasC1GraphEnd M H → IsHelicoidWithAxis H Z →
      let Θ : E3 → E3 := fun x => c • U x
      HasC1GraphEnd (Θ '' M) (Θ '' H) ∧ IsHelicoidWithAxis (Θ '' H) (Θ '' Z)

private def expectedClaim33Part1 : Prop :=
  ∀ (V : E3 ≃ᵢ E3) {p p' : ℝ}, p ≠ 0 → p' ≠ 0 →
    V '' helicoidSurface p = helicoidSurface p' →
    ∃ (DV : E3 ≃ₗᵢ[ℝ] E3) (ε₁ ε₂ ε₃ ϑ₁ : ℝ),
      (∀ x : E3, V x = DV x + V 0) ∧
      |p'| = |p| ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ (ε₃ = 1 ∨ ε₃ = -1) ∧
      let ιV : ℝ × ℝ → ℝ × ℝ := fun b => (ε₁ * b.1, ε₂ * b.2 + ϑ₁)
      (∀ b : ℝ × ℝ, V (helicoidMap p b) = helicoidMap p' (ιV b)) ∧
      (∀ b : ℝ × ℝ, DV (helicoidNormal p b) = ε₃ • helicoidNormal p' (ιV b)) ∧
      (∀ b v w : ℝ × ℝ,
        helicoidInducedMetric p' (ιV b) (ε₁ * v.1, ε₂ * v.2) (ε₁ * w.1, ε₂ * w.2) =
          helicoidInducedMetric p b v w)

private def expectedLemma35 : Prop :=
  ∀ {M H Z ℓ : Set E3} {c : ℝ}, 0 < c → ∀ (V : E3 ≃ᵢ E3),
    InClassC M → IsClassCData M H Z ℓ →
      let Θ : E3 → E3 := fun x => c • V x
      InClassC (Θ '' M) ∧ IsClassCData (Θ '' M) (Θ '' H) (Θ '' Z) (Θ '' ℓ)

private def expectedProposition310Part5 : Prop :=
  ∀ {M : Set E3} {p : ℝ}, InStandardPosition M p →
    let RZ : E3 → E3 := fun x => coordinateToEuclidean ![-WithLp.ofLp x 0, -WithLp.ofLp x 1, WithLp.ofLp x 2]
    let RL : E3 → E3 := fun x => coordinateToEuclidean ![WithLp.ofLp x 0, -WithLp.ofLp x 1, -WithLp.ofLp x 2]
    RZ '' M = M ∧ RL '' M = M ∧
      (∀ x : E3, RZ (RL x) = coordinateToEuclidean ![-WithLp.ofLp x 0, WithLp.ofLp x 1, -WithLp.ofLp x 2]) ∧
      (RZ ∘ RL) '' M = M

private def expectedProposition46 : Prop :=
  (∀ M_WHW : Set E3, IsEmbeddedHe1 M_WHW → InClassC M_WHW) ∧
  (∀ M_HW : Set E3, IsHW08SymmetricNonperiodic M_HW → InClassC M_HW) ∧
  (∃ M : Set E3, InClassC M)

private def expectedDefLem91Part3 : Prop :=
  ∀ {x : ℝ}, 0 ≤ x → x < 1 →
    (∑' n : ℕ, paperHalfPeriodCoefficient (n + 1) * x ^ (n + 1)) ≤
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ (n + 1)) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * x ^ (n + 1)) = x * (1 + x) / (1 - x) ^ 3

private def expectedLemma105Part2 : Prop :=
  ∀ {t : ℝ}, 0 < t → t ≤ 1 / 4 →
    smallVerticalUpper t ∈ Ioo (1 / 2 : ℝ) 1

private def expectedDefLem108 : Prop :=
  ∀ {t a : ℝ} (ht : 0 < t), a ∈ Ioo (0 : ℝ) 1 →
    (∀ y : ℝ, (1 / 2 : ℂ) + I * (y : ℂ) ∉ (rhombicPeriodPair (1 / t) (one_div_pos.mpr ht)).lattice) ∧
    (originalSigmaPeriod t a).re =
      -(∫ y : ℝ in (-(1 / (2 * t)))..(1 / (2 * t)),
        (I * (t : ℂ) * thetaA t a ((I * (t : ℂ)) * ((1 / 2 : ℂ) + I * (y : ℂ)))) * I).re

private def expectedLemma1011 : Prop :=
  ∀ {t : ℝ}, 0 < t → t ≤ 1 / 8 →
    ∀ {x : ℂ}, leftNome t ≤ ‖x‖ → ‖x‖ ≤ (leftNome t)⁻¹ →
      jacobiPairProduct (jacobiNome (1 / t)) x ≠ 0 ∧
      jacobiProductError (jacobiNome (1 / t)) (leftRootR t) (leftKappa t) x =
        jacobiSmallCorrection (jacobiNome (1 / t)) (leftRootR t) (leftKappa t) x *
          ((1 - (leftRootR t : ℂ) * x) * (1 + (leftBeta t : ℂ) / x)) ^ 2 ∧
      ‖jacobiSmallCorrection (jacobiNome (1 / t)) (leftRootR t) (leftKappa t) x - 1‖ ≤
        40 * leftKappa t * leftNome t

private def expectedLemma113Literal : Prop :=
  (7 / 5 : ℝ) < ellipticVerticalUpper ∧ ellipticVerticalUpper < 141 / 100

private def expectedLemma119Literal : Prop :=
  (17 / 20 : ℝ) < rootTLower ∧ (rootTLower : ℝ) < rootTUpper ∧ (rootTUpper : ℝ) < 9 / 10 ∧
  0 < originalPeriodAlong rootTLower ∧ originalPeriodAlong rootTUpper < 0

private def expectedLemma1110Literal : Prop :=
  Icc (rootTLower : ℝ) rootTUpper ⊆ Ioo (0 : ℝ) ellipticVerticalUpper ∧
  (5936860965140 / 10 ^ 13 : ℝ) <
    (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ) ∧
  (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ) <
    (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ) ∧
  (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ) <
    (5936860965150 / 10 ^ 13 : ℝ) ∧
  ∀ t ∈ Icc (rootTLower : ℝ) rootTUpper,
    verticalA t ∈ Icc
      (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ)
      (4409686737857433550400689051219 / 7427640235712281649394745344000 : ℝ)

private def expectedDefThm121Part1 : Prop :=
  AnalyticOnNhd ℂ paperPhi0 certifiedPeriodPair.latticeᶜ ∧
  (∀ z ω : ℂ, ω ∈ certifiedPeriodPair.lattice → paperPhi0 (z + ω) = paperPhi0 z) ∧
  (∀ z, z ∉ certifiedPeriodPair.lattice → z - a0 ∉ certifiedPeriodPair.lattice →
    z + a0 ∉ certifiedPeriodPair.lattice → paperPhi0 z = Phi0 z) ∧
  (∀ z, z ∉ certifiedPeriodPair.lattice →
    Nonempty (PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) ∧
    ∀ c : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z,
      X0global z = fun j => (c.integral (fun w => paperPhi0 w j)).re) ∧
  (∀ z ω : ℂ, z ∉ certifiedPeriodPair.lattice → ω ∈ certifiedPeriodPair.lattice →
    X0global (z + ω) = X0global z) ∧
  X0global 1 = 0 ∧
  paperX0 onePt = 0 ∧
  (∀ (z : ℂ) (hz : z ∉ certifiedPeriodPair.lattice),
    paperX0 ⟨periodTorusProjection certifiedPeriodPair z,
      fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩ =
        coordinateToEuclidean (X0global z)) ∧
  paperM0 = range paperX0

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_lemma_3_2_part_1, ``expectedLemma32Part1),
      (`TwoAxisHelicoid.Paper.paper_lemma_3_2_part_2, ``expectedLemma32Part2),
      (`TwoAxisHelicoid.Paper.paper_claim_3_3_part_1, ``expectedClaim33Part1),
      (`TwoAxisHelicoid.Paper.paper_lemma_3_5, ``expectedLemma35),
      (`TwoAxisHelicoid.Paper.paper_proposition_3_10_part_5, ``expectedProposition310Part5),
      (`TwoAxisHelicoid.Paper.paper_proposition_4_6, ``expectedProposition46),
      (`TwoAxisHelicoid.Paper.paper_deflem_9_1_part_3, ``expectedDefLem91Part3),
      (`TwoAxisHelicoid.Paper.paper_lemma_10_5_part_2, ``expectedLemma105Part2),
      (`TwoAxisHelicoid.Paper.paper_deflem_10_8, ``expectedDefLem108),
      (`TwoAxisHelicoid.Paper.paper_lemma_10_11, ``expectedLemma1011),
      (`TwoAxisHelicoid.Paper.paper_lemma_11_3_literal, ``expectedLemma113Literal),
      (`TwoAxisHelicoid.Paper.paper_lemma_11_9_literal, ``expectedLemma119Literal),
      (`TwoAxisHelicoid.Paper.paper_lemma_11_10_literal, ``expectedLemma1110Literal),
      (`TwoAxisHelicoid.Paper.paper_defthm_12_1_part_1, ``expectedDefThm121Part1)] do
    let some info := env.find? proof | throwError "FAITHFUL_STATEMENT_MISSING: {proof}"
    let some expectedInfo := env.find? goal | throwError "FAITHFUL_EXPECTED_TYPE_MISSING: {goal}"
    let correct ← liftTermElabM do
      let levels ← expectedInfo.levelParams.mapM (fun _ => mkFreshLevelMVar)
      Meta.isDefEq info.type (mkConst goal levels)
    unless correct do
      throwError "FAITHFUL_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "FAITHFUL_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"FAITHFUL_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "FAITHFUL_ALIGNMENT_TYPES_CHECKED"
