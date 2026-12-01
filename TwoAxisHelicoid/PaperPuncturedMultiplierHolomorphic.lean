import TwoAxisHelicoid.PaperPuncturedMultiplierBundle
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import TwoAxisHelicoid.PaperQuadraticLineHolomorphicEquiv

/-! Holomorphy in the ordinary pullback atlas on the punctured multiplier
line. The square map is holomorphic even at its zero section. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def puncturedTorusHolomorphicInclusion :
    ContMDiffMap 𝓘(ℂ) 𝓘(ℂ) (PuncturedPeriodTorus L) (PeriodTorus L) ω :=
  ⟨Subtype.val,contMDiff_subtype_val (U := puncturedPeriodTorusOpen L)⟩

instance puncturedMultiplierFiber_holomorphic :
    ContMDiffVectorBundle ω ℂ (PuncturedMultiplierFiber L χ) 𝓘(ℂ) :=
  inferInstanceAs (ContMDiffVectorBundle ω ℂ
    ((puncturedTorusHolomorphicInclusion L) *ᵖ (analyticMultiplierBundleCore L χ).Fiber) 𝓘(ℂ))

theorem puncturedMultiplierCoefficient_holomorphic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (puncturedMultiplierCoefficient L χ) := by
  intro v
  have h : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (id : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) → _) v := contMDiffAt_id
  have hc := (Bundle.contMDiffAt_totalSpace.mp h).2
  have hp := hc.pow 2
  change ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
    (fun w : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) =>
      ((trivializationAt ℂ (PuncturedMultiplierFiber L χ) v.1 w).2 : ℂ)^2) v at hp
  have he : (fun w : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) =>
      ((trivializationAt ℂ (PuncturedMultiplierFiber L χ) v.1 w).2 : ℂ)^2)=
        puncturedMultiplierCoefficient L χ := by
    funext w
    exact multiplier_bundle_local_square L χ v.1.1 ⟨w.1.1,w.2⟩
  rwa [he] at hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.puncturedMultiplierCoefficient_holomorphic
