import TwoAxisHelicoid.PaperMultiplierCotangentSquare
import TwoAxisHelicoid.SpinorRegularity

/-! The theta spinor as an actual section of the holomorphic multiplier line,
including analyticity on the punctured torus and its genuine cotangent square.
The chosen total value at the puncture is not asserted to be analytic there. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold TensorProduct

variable {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ)

def thetaSpinorLineSection : MultiplierLineSection (rhombicPeriodPair t ht)
    (latticeSpinParity (rhombicPeriodPair t ht) m) :=
  multiplierSectionFromScalar _ _ (thetaSpinor t a m) (fun z v => thetaSpinor_multiplier_lattice ht m v z)

def thetaSpinorSectionMap : PeriodTorus (rhombicPeriodPair t ht) →
    (analyticMultiplierBundleCore (rhombicPeriodPair t ht)
      (latticeSpinParity (rhombicPeriodPair t ht) m)).TotalSpace :=
  multiplierBundleSectionMap _ _ (thetaSpinorLineSection ht a m)

/-- The descended theta spinor is holomorphic at every point of the actual
punctured torus, even at its zeros. -/
theorem thetaSpinorSectionMap_analyticAt (q : PeriodTorus (rhombicPeriodPair t ht))
    (hq : q≠0) : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (thetaSpinorSectionMap ht a m) q := by
  let L := rhombicPeriodPair t ht
  let χ := latticeSpinParity L m
  apply (multiplierBundleSectionMap_analyticAt_iff L χ (thetaSpinorLineSection ht a m) q).mpr
  have plane : multiplierSectionPlane L χ (thetaSpinorLineSection ht a m)=thetaSpinor t a m :=
    multiplierSectionFromScalar_plane _ _ _ _
  rw [plane]
  have regular : chartAt ℂ q q∉L.lattice := by
    intro h
    apply hq
    exact (periodTorus_chart_representative L q).symm.trans ((periodTorusProjection_eq_zero L _).mpr h)
  have chart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ q) q := by
    simpa only [mfld_simps] using!
      (contMDiffAt_extChartAt (I := 𝓘(ℂ)) (x := q) (n := ω))
  have analytic := (thetaSpinor_analyticAt (a := a) ht m regular).contDiffAt.contMDiffAt.comp q chart
  apply analytic.congr_of_eventuallyEq
  filter_upwards [multiplierChartLift_on_chart L (mem_chart_source ℂ q)] with b hb
  exact congrArg (thetaSpinor t a m) hb

/-- The square of the descended section, pulled back by the genuine cover,
is precisely ψ² dz. This is an equality of actual covectors. -/
theorem thetaSpinorSectionMap_square (z u : ℂ) :
    (multiplierSpinCotangentMap (rhombicPeriodPair t ht)
      (latticeSpinParity (rhombicPeriodPair t ht) m)
      (thetaSpinorSectionMap ht a m (periodTorusProjection (rhombicPeriodPair t ht) z))).2
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection (rhombicPeriodPair t ht)) z u) =
        (thetaSpinor t a m z)^2*u := by
  let L := rhombicPeriodPair t ht
  let χ := latticeSpinParity L m
  let q := periodTorusProjection L z
  let e : SignFiber L χ q := ⟨latticeSignCoverMk L χ (z,0),rfl⟩
  let S := thetaSpinorLineSection ht a m
  have coefficient : (S q).1 e = thetaSpinor t a m z :=
    congrFun (multiplierSectionFromScalar_plane L χ (thetaSpinor t a m)
      (fun z v => thetaSpinor_multiplier_lattice ht m v z)) z
  change multiplierSpinSquareFiber L χ q (multiplierBundleFiberEquiv L χ q (S q))
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z u) = _
  have square := multiplierSpinCotangentMap_tensor_square L χ q (S q) e
  change multiplierSpinSquareFiber L χ q (multiplierBundleFiberEquiv L χ q (S q)) =
    multiplierCanonicalSquare L χ q e (S q ⊗ₜ S q) at square
  calc
    _ = multiplierCanonicalSquare L χ q e (S q ⊗ₜ S q)
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z u) :=
      congrArg (fun f : TorusCanonicalFiber L q =>
        f (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z u)) square
    _ = (S q).1 e*(S q).1 e*u := multiplierCanonicalSquare_pullback L χ z e (S q) (S q) u
    _ = _ := by rw [coefficient]; ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.thetaSpinorSectionMap_analyticAt
#print axioms TwoAxisHelicoid.Paper.thetaSpinorSectionMap_square
