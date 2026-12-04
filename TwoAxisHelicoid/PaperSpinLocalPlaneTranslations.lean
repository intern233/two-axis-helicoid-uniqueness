import TwoAxisHelicoid.PaperSpinSmallDisplacementDiffeomorphism
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Bounded
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

/-- In any prescribed disk, all sufficiently small translations of its
center are realized by actual supported smooth ambient diffeomorphisms.
The action equals the translation on an entire inner disk. -/
theorem spin_small_local_translations (p:ℂ) {R:ℝ} (hR:0<R):
    ∃ δ:ℝ,0<δ ∧ ∀ v:ℂ,‖v‖<δ→∃ H:ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ,
      (∀ z∈closedBall p (R/2),H z=z+v) ∧ (∀ z∉ball p R,H z=z) := by
  let b:ContDiffBump p:=⟨R/2,R,by linarith,by linarith⟩
  have sm:ContDiff ℝ ∞ (b:ℂ→ℝ):=b.contDiff
  obtain ⟨D,bd⟩:=b.hasCompactSupport.fderiv (𝕜:=ℝ) |>.exists_bound_of_continuous
    (sm.continuous_fderiv (by simp))
  let C:=max D 1
  have cp:0<C:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1/(2*C),by positivity,?_⟩
  intro v hv
  let g:=fun x:ℂ=>b x • v
  have sg:ContDiff ℝ ∞ g:=sm.smul contDiff_const
  have bound (x:ℂ):‖fderiv ℝ g x‖≤1/2:=by
    have der: fderiv ℝ g x=(fderiv ℝ (b:ℂ→ℝ) x).smulRight v:=
      ((sm.differentiable (by simp) x).hasFDerivAt.smul_const v).fderiv
    rw [der,ContinuousLinearMap.norm_smulRight_apply]
    have bC:‖fderiv ℝ (b:ℂ→ℝ) x‖≤C:=(bd x).trans (le_max_left _ _)
    have mid:=mul_le_mul_of_nonneg_right bC (norm_nonneg v)
    have num:‖v‖*(2*C)<1:=(lt_div_iff₀ (by positivity)).mp hv
    nlinarith
  refine ⟨spinSmallDisplacement g sg bound,?_,?_⟩
  · intro x hx
    rw [spinSmallDisplacement_apply]
    change x+b x • v=x+v
    rw [b.one_of_mem_closedBall hx,one_smul]
  · intro x hx
    rw [spinSmallDisplacement_apply]
    change x+b x • v=x
    have off:b.rOut≤dist x p:=le_of_not_gt hx
    rw [b.zero_of_le_dist off,zero_smul,add_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_small_local_translations
