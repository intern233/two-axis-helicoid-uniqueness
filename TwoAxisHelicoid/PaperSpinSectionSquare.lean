import TwoAxisHelicoid.PaperSpinorBundleSection

/-! General actual-section analytic descent and cotangent square, for use
with both spinors of one immersion in the SAME multiplier line. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold TensorProduct
set_option maxHeartbeats 1800000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

theorem multiplierSectionFromScalar_analyticAt (f : ℂ → ℂ)
    (hf : ∀ z (ν : L.lattice),f (z+ν.1)=paritySign (χ ν)*f z)
    (ha : ∀ z∉L.lattice,AnalyticAt ℂ f z) (q : PeriodTorus L) (hq : q≠0) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (multiplierBundleSectionMap L χ (multiplierSectionFromScalar L χ f hf)) q := by
  apply (multiplierBundleSectionMap_analyticAt_iff L χ _ q).mpr
  rw [multiplierSectionFromScalar_plane]
  have regular : chartAt ℂ q q∉L.lattice := by
    intro h
    exact hq ((periodTorus_chart_representative L q).symm.trans ((periodTorusProjection_eq_zero L _).mpr h))
  have chart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ q) q := by
    simpa only [mfld_simps] using! (contMDiffAt_extChartAt (I:=𝓘(ℂ)) (x:=q) (n:=ω))
  have h := (ha _ regular).contDiffAt.contMDiffAt.comp q chart
  apply h.congr_of_eventuallyEq
  filter_upwards [multiplierChartLift_on_chart L (mem_chart_source ℂ q)] with b hb
  exact congrArg f hb

def spinSectionSquare (S : MultiplierLineSection L χ) (q : PeriodTorus L) : TorusCanonicalFiber L q :=
  (multiplierSpinCotangentMap L χ (multiplierBundleSectionMap L χ S q)).2

theorem spinSectionSquare_pullback (S : MultiplierLineSection L χ) (z v : ℂ) :
    spinSectionSquare L χ S (periodTorusProjection L z)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z v)=
        (multiplierSectionPlane L χ S z)^2*v := by
  let q := periodTorusProjection L z
  let e : SignFiber L χ q := ⟨latticeSignCoverMk L χ (z,0),rfl⟩
  have square := multiplierSpinCotangentMap_tensor_square L χ q (S q) e
  change spinSectionSquare L χ S q=multiplierCanonicalSquare L χ q e (S q ⊗ₜ S q) at square
  rw [square,multiplierCanonicalSquare_pullback]
  change (multiplierSectionPlane L χ S z)*(multiplierSectionPlane L χ S z)*v=_
  ring

/-- This is precisely the three-covector expression in Definition 8.1(6). -/
def spinPairCotangentForm (S T : MultiplierLineSection L χ) (q : PeriodTorus L) :
    Fin 3 → TorusCanonicalFiber L q :=
  ![spinSectionSquare L χ S q-spinSectionSquare L χ T q,
    I • (spinSectionSquare L χ S q+spinSectionSquare L χ T q),
    (1/2:ℂ) • (spinSectionSquare L χ (S+T) q-spinSectionSquare L χ (S-T) q)]

theorem spinPairCotangentForm_pullback (S T : MultiplierLineSection L χ) (z v : ℂ) :
    (fun j => spinPairCotangentForm L χ S T (periodTorusProjection L z) j
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z v))=
    fun j => (![ (multiplierSectionPlane L χ S z)^2-(multiplierSectionPlane L χ T z)^2,
      I*((multiplierSectionPlane L χ S z)^2+(multiplierSectionPlane L χ T z)^2),
      2*multiplierSectionPlane L χ S z*multiplierSectionPlane L χ T z] : Fin 3 → ℂ) j*v := by
  ext j
  fin_cases j <;> dsimp [spinPairCotangentForm]
  all_goals simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
  all_goals rw [spinSectionSquare_pullback,spinSectionSquare_pullback]
  · ring
  · ring
  · change (1/2:ℂ)*(((multiplierSectionPlane L χ S z+multiplierSectionPlane L χ T z)^2*v)-
      ((multiplierSectionPlane L χ S z-multiplierSectionPlane L χ T z)^2*v))=_
    ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierSectionFromScalar_analyticAt
#print axioms TwoAxisHelicoid.Paper.spinPairCotangentForm_pullback
