/- Local adaptation under Apache-2.0 from qinz1yang/differential-geometry
commit 13c41a632efb8fbf93101c8a20f2a9214ab33240. Imports relocated;
autoImplicit=false explicit. See SOURCE_MAP.json and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false


set_option autoImplicit false

namespace DifferentialGeometry

variable {𝕜 E F : Type*}
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem iteratedFDeriv_pi
    {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} {f : ι → E → F} {x : E}
    (hf : ∀ i, ContDiffAt 𝕜 n (f i) x) {r : ℕ} (hr : (r : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv 𝕜 r (fun y i => f i y) x =
      ContinuousMultilinearMap.pi (fun i => iteratedFDeriv 𝕜 r (f i) x) := by
  have hpi : ContDiffAt 𝕜 n (fun y i => f i y) x :=
    contDiffAt_pi' (fun i => hf i)
  ext m i
  rw [ContinuousMultilinearMap.pi_apply]
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => F) i) hpi hr
  have hfun :
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => F) i ∘
        fun y (j : ι) => f j y) = f i := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

end DifferentialGeometry
