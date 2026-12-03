import TwoAxisHelicoid.PaperTranslatedHeightInverse
import TwoAxisHelicoid.HolomorphicImmersionCoordinateChange

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology Bornology
open scoped Topology

/-- The meromorphic Gauss map of the immersion composed with its true
holomorphic height inverse is its actual Gauss map in the height parameter. -/
theorem exterior_gauss_of_inverse_height {Y : ℂ → Fin 3 → ℝ} {H K : ℂ → ℂ}
    (kt : Tendsto K (cobounded ℂ) (𝓝[≠] 0))
    (hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z)
    (yy : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z)
    (right : ∀ᶠ w in cobounded ℂ, H (K w)=w ∧ AnalyticAt ℂ K w) :
    ∀ᶠ w in cobounded ℂ, deriv K w≠0 ∧ immersionGaussMap (Y ∘ K) w=immersionGaussMap Y (K w) := by
  obtain ⟨r,_,good⟩ := hasBasis_cobounded_norm.mem_iff.mp right
  filter_upwards [eventually_cobounded_le_norm (E:=ℂ) (r+1),kt.eventually hh,kt.eventually yy] with w big h y
  have far : r<‖w‖ := by linarith
  have k := (good far.le).2.differentiableAt
  have eq : H ∘ K =ᶠ[𝓝 w] id := Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds far)
    fun u hu => (good (show r<‖u‖ from hu).le).1
  have chain := (deriv_comp w h k).symm.trans (eq.deriv_eq.trans (deriv_id w))
  have non : deriv K w ≠ 0 := fun hz=>by rw [hz,mul_zero] at chain; exact zero_ne_one chain
  exact ⟨non,immersionGaussMap_comp_holomorphic y k.hasDerivAt non⟩

end TwoAxisHelicoid.Paper
