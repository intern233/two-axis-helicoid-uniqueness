module

public import TwoAxisHelicoid.CompactRayVelocityAsymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace Topology

/-- The actual Cartesian velocity on a family of imaginary parameter
rays is controlled by the growing Gauss term when its positive real
scale and its nonvanishing leading amplitude are measured. This gives
a circle transverse to both position and velocity at large radius. -/
theorem growing_gauss_strip_radial {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {W g : X → ℝ → ℂ} {v : ℂ} (vn : v≠0) (imag : conj v= -v)
    {U : ℝ → ℝ} (grow : Tendsto U atTop atTop) {A : ℝ × X → ℂ}
    (ca : ∀ x∈K, ContinuousAt A (0,x) ∧ A (0,x)≠0)
    (position : ∀ᶠ t : ℝ in atTop, ContinuousOn (fun x => W x t) K)
    (measured : ∀ᶠ t : ℝ in atTop, ∀ x∈K, g x t=(U t:ℂ)*A (t⁻¹,x) ∧
      HasDerivAt (W x) ((conj (v/g x t)-v*g x t)/2) t) :
    ∀ L : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x∈K, L<‖W x t‖ ∧
      0 < inner ℝ (W x t) ((conj (v/g x t)-v*g x t)/2) := by
  let a (x : X) := A (0,x)
  let P (x : X) := (-v/2)*a x
  let F (s : ℝ × X) := A s/a s.2
  let J (s : ℝ × X) := (conj (A s))⁻¹/a s.2
  let e (t : ℝ) := (((U t:ℂ))⁻¹)^2
  have ac {x : X} (hx : x∈K) : ContinuousAt a x := (ca x hx).1.comp (continuous_const.prodMk continuous_id).continuousAt
  have leading {x : X} (hx : x∈K) : a x≠0 := (ca x hx).2
  have pn (x : X) (hx : x∈K) : P x≠0 := mul_ne_zero (div_ne_zero (neg_ne_zero.mpr vn) (by norm_num)) (leading hx)
  have cp : ContinuousOn P K := fun x hx => (continuousAt_const.mul (ac hx)).continuousWithinAt
  have normalized (x : X) (hx : x∈K) : ContinuousAt F (0,x) ∧ F (0,x)=1 ∧ ContinuousAt J (0,x) := by
    have den : ContinuousAt (fun p : ℝ × X => a p.2) (0,x) := (ac hx).comp_of_eq (continuous_snd.continuousAt (x:=((0:ℝ),x))) rfl
    refine ⟨(ca x hx).1.div den (leading hx),div_self (leading hx),?_⟩
    exact ((continuous_conj.continuousAt.comp (ca x hx).1).inv₀ ((map_ne_zero _).mpr (leading hx))).div den (leading hx)
  have invlim : Tendsto (fun t : ℝ => ((U t:ℂ))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_inv,ofReal_zero] using
      (continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp (tendsto_inv_atTop_zero.comp grow)
  have small : Tendsto e atTop (𝓝 0) := by simpa only [zero_pow (by decide : 2≠0)] using invlim.pow 2
  apply compact_ray_velocity_gives_radial_growth (P:=P) hk cp pn normalized grow small position
  filter_upwards [measured,grow.eventually_gt_atTop 0] with t ht pos
  intro x hx
  have un : (U t:ℂ)≠0 := ofReal_ne_zero.mpr pos.ne'
  have an := leading hx
  let f := A (t⁻¹,x)
  let u : ℂ := U t
  have uc : conj u=u := conj_ofReal _
  have eq : g x t=u*f := (ht x hx).1
  refine ⟨(ht x hx).2,?_⟩
  apply (div_eq_iff (pn x hx)).mpr
  change (conj (v/g x t)-v*g x t)/2=u*(f/a x+(u⁻¹)^2*((conj f)⁻¹/a x))*((-v/2)*a x)
  rw [eq]
  simp only [div_eq_mul_inv, map_mul, map_inv₀, uc, imag, mul_inv_rev]
  have nonu : u≠0 := un
  field_simp [nonu,an]
  ring

end TwoAxisHelicoid
