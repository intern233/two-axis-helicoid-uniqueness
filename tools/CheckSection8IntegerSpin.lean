import TwoAxisHelicoid.PaperSection8IntegerSpinBridge
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks for Definition-Proposition 8.5(2) (geometric
Weierstrass-spinor factorization) and Definition-Proposition 8.5(3) Sentence 4 (arbitrary `m : ℤ`
literal `SurfaceSpinIsomorphic` between `𝓢_{ι_M ∘ X}` and `𝓢_m|_{𝕋_t \ {0}}`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace ComplexConjugate

private def expectedDefProp85Part2 : Prop :=
  ∀ {N : E3 → E3} {t a c : ℝ} (ht : 0 < t), a ∈ Ioo (0 : ℝ) 1 → ∀ (m : ℤ)
    (Xg : ℂ → Fin 3 → ℝ),
    (∀ z ∉ (rhombicPeriodPair t ht).lattice, ∀ v : ℂ,
      paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
        (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
        I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
          (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1)) * v) →
    (rhombicPeriodPair t ht).weierstrassP (a : ℂ) = (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1) →
    (∀ z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a,
      stereoGauss (N (coordinateToEuclidean (Xg z))) = thetaGauss t a m z) →
    ∀ {z : ℂ}, z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a → ∀ (v : ℂ),
    stereoGauss (N (coordinateToEuclidean (Xg z))) *
        paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
          (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
      (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * (thetaSpinor t a m z) ^ 2 * v ∧
    ((c : ℂ) * (thetaSigma t a)⁻¹ ^ 2) *
      (multiplierSpinCotangentMap (rhombicPeriodPair t ht)
        (latticeSpinParity (rhombicPeriodPair t ht) m)
        (thetaSpinorSectionMap ht a m (periodTorusProjection (rhombicPeriodPair t ht) z))).2
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection (rhombicPeriodPair t ht)) z v) =
      stereoGauss (N (coordinateToEuclidean (Xg z))) *
        paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
          (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v)

private def expectedDefProp85Part3InducedIso : Prop :=
  ∀ {M : Set E3}, IsEmbeddedMinimalPuncturedTorus M →
    ∀ {N : E3 → E3} {S : ChartedSpace ℂ M}, IsComplexStructureOf M N S →
    ContinuousOn N M → (∀ x ∈ M, ‖N x‖ = 1) →
    ∀ {t a c : ℝ} (ht : 0 < t), a ∈ Ioo (0 : ℝ) 1 → c ≠ 0 → ∀ (m : ℤ),
    letI := S
    ∀ (X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M),
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
      ∀ (Xg : ℂ → Fin 3 → ℝ),
        (∀ z, ∀ hz : z ∉ (rhombicPeriodPair t ht).lattice,
          WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
            fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩ : E3) = Xg z) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, Xg (-z) = ![-Xg z 0, Xg z 1, -Xg z 2]) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, Xg (conj z) = ![Xg z 0, -Xg z 1, -Xg z 2]) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, ∀ v : ℂ,
          paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
            (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
            I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
              (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1)) * v) →
        (rhombicPeriodPair t ht).weierstrassP (a : ℂ) = (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1) →
        (∀ z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a,
          stereoGauss (N (coordinateToEuclidean (Xg z))) = thetaGauss t a m z) →
        let L := rhombicPeriodPair t ht
        let χ := latticeSpinParity L m
        let X_map : (puncturedPeriodTorusOpen L) → Fin 3 → ℝ :=
          fun q => WithLp.ofLp (X q : E3)
        ∃ hX_conf : IsConformalSurfaceImmersion X_map,
          SurfaceSpinIsomorphic
            (InducedSpinFiber X_map hX_conf)
            (OpenSubsetSpinFiber (puncturedPeriodTorusOpen L)
              (analyticMultiplierBundleCore L χ).Fiber)
            (inducedSpinSquare X_map hX_conf)
            (openSubsetSpinSquare (puncturedPeriodTorusOpen L)
              (analyticMultiplierBundleCore L χ).Fiber
              (multiplierSpinCotangentMap L χ))

/-- The whole-domain coefficient is computed from the original immersion and agrees with the
finite stereographic product on its regular domain. -/
private def expectedDefProp85Part2Global : Prop :=
  ∀ {M : Set E3}, IsEmbeddedMinimalPuncturedTorus M →
    ∀ {N : E3 → E3} {S : ChartedSpace ℂ M}, IsComplexStructureOf M N S →
    ContinuousOn N M → (∀ x ∈ M, ‖N x‖ = 1) →
    ∀ {t a c : ℝ} (ht : 0 < t), a ∈ Ioo (0 : ℝ) 1 → c ≠ 0 → ∀ (m : ℤ),
    letI := S
    ∀ (X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M),
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
      ∀ (Xg : ℂ → Fin 3 → ℝ),
        (∀ z, ∀ hz : z ∉ (rhombicPeriodPair t ht).lattice,
          WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
            fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩ : E3) = Xg z) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, Xg (-z) = ![-Xg z 0, Xg z 1, -Xg z 2]) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, Xg (conj z) = ![Xg z 0, -Xg z 1, -Xg z 2]) →
        (∀ z ∉ (rhombicPeriodPair t ht).lattice, ∀ v : ℂ,
          paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
            (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v) =
            I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
              (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1)) * v) →
        (rhombicPeriodPair t ht).weierstrassP (a : ℂ) = (((Real.pi / t : ℝ) : ℂ) - thetaZeta t 1) →
        (∀ z ∉ gaussLogPoleSet (rhombicPeriodPair t ht) a,
          stereoGauss (N (coordinateToEuclidean (Xg z))) = thetaGauss t a m z) →
        let L := rhombicPeriodPair t ht
        let phi := puncturedImmersionCoefficient L Xg
        let A := fun z => -(phi z 0 + I * phi z 1)
        let k := (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2
        (∀ z ∉ L.lattice, AnalyticAt ℂ A z ∧ ∀ v : ℂ,
          A z * v = k * (thetaSpinor t a m z)^2 * v ∧
          A z * v = k * (multiplierSpinCotangentMap L (latticeSpinParity L m)
            (thetaSpinorSectionMap ht a m (periodTorusProjection L z))).2
              (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z v)) ∧
        (∀ z ∉ gaussLogPoleSet L a, ∀ v : ℂ,
          A z * v = stereoGauss (N (coordinateToEuclidean (Xg z))) *
            paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
              (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v))

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_defprop_8_5_part_2, ``expectedDefProp85Part2),
      (`TwoAxisHelicoid.Paper.paper_defprop_8_5_part_2_global, ``expectedDefProp85Part2Global),
      (`TwoAxisHelicoid.Paper.paper_defprop_8_5_part_3_induced_iso, ``expectedDefProp85Part3InducedIso)] do
    let some info := env.find? proof | throwError "INT_SPIN_STATEMENT_MISSING: {proof}"
    if info.isUnsafe then throwError "INT_SPIN_STATEMENT_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "INT_SPIN_EXPECTED_TYPE_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "INT_SPIN_STATEMENT_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "INT_SPIN_STATEMENT_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "INT_SPIN_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "INT_SPIN_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"INT_SPIN_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "SECTION8_INT_SPIN_TYPES_CHECKED"
