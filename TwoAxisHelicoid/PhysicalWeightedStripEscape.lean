import TwoAxisHelicoid.WeightedStripGaussAmplitude
import TwoAxisHelicoid.WeierstrassGrowingStrip
import TwoAxisHelicoid.EmbeddedHorizontalLevelRays

namespace TwoAxisHelicoid
open Complex Set Filter Metric Bornology Topology
open scoped ComplexConjugate RealInnerProductSpace Topology

/-- All translates by a real height escape together along a ray with
nonzero imaginary velocity. The bound even holds for unbounded heights. -/
theorem exterior_eventually_on_horizontal_strip {P : ℂ → Prop} {v : ℂ} (vi : v.im≠0)
    (far : ∀ᶠ w in cobounded ℂ, P w) :
    ∀ᶠ t : ℝ in atTop, ∀ x : ℝ, P ((x:ℂ)+(t:ℂ)*v) := by
  obtain ⟨R,_,outside⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).eventually_iff.mp far
  filter_upwards [(tendsto_id.atTop_mul_const (abs_pos.mpr vi)).eventually_gt_atTop R,
    eventually_gt_atTop (0:ℝ)] with t large pos
  intro x
  apply outside
  change (x:ℂ)+(t:ℂ)*v∉closedBall (0:ℂ) R
  rw [mem_closedBall_zero_iff]
  apply not_le.mpr
  have h := abs_im_le_norm ((x:ℂ)+(t:ℂ)*v)
  simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,zero_add,abs_mul,abs_of_pos pos] at h
  exact large.trans_le h

private theorem real_power_scale_to_infinity (m : ℤ) {ρ : ℝ} (pos : 0<ρ) :
    Tendsto (fun t : ℝ => t^m*Real.exp (ρ*t)) atTop atTop := by
  have lim := exponentialPowerRay_escape m (μ:=(ρ:ℂ)) (show 0<(ρ:ℂ).re from pos)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simpa only [ofReal_re] using exponentialPowerRay_norm m (ρ:ℂ) ht

/-- Uniform outward transversality of both actual horizontal spatial
ends for an arbitrary integer Gauss power. The scale may grow or shrink
on the given side. Only continuity at zero of the holomorphic unit
is used once the measured exterior derivative is known. -/
theorem physical_weighted_strip_escape {Y : ℂ → Fin 3 → ℝ} (m : ℤ) {c v : ℂ}
    {ρ : ℝ} (non : ρ≠0) (realDir : c*v=(ρ:ℂ)) (imag : conj v= -v) (vi : v.im≠0)
    {B : ℂ → ℂ} (cb : ContinuousAt B 0) (bn : B 0≠0) {K : Set ℝ} (hk : IsCompact K)
    (forms : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (w^m*exp (c*w)*B w⁻¹) 1)) w) :
    let w := fun x t : ℝ => (x:ℂ)+(t:ℂ)*v
    let W := fun x t => spatialGraphProjection 0 1 (Y (w x t))
    ∀ L : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x∈K, L<‖W x t‖ ∧
      0 < inner ℝ (W x t) (deriv (W x) t) := by
  intro w W
  let g (x t : ℝ) := (w x t)^m*exp (c*(w x t))*B (w x t)⁻¹
  let D (x t : ℝ) := (conj (v/g x t)-v*g x t)/2
  let A := weightedStripGaussAmplitude m c v B
  have vn : v≠0 := fun z => vi (by rw [z]; rfl)
  have reg (x : ℝ) : ContinuousAt A (0,x) ∧ A (0,x)≠0 :=
    let a := weighted_strip_gauss_amplitude_regular m c vn cb bn x
    ⟨a.1,a.2.2⟩
  have data := exterior_eventually_on_horizontal_strip vi forms
  have start : ∀ᶠ t : ℝ in atTop, ContinuousOn (fun x => W x t) K := by
    filter_upwards [data] with t h
    intro x _
    have shift : Continuous (fun s : ℝ => (s:ℂ)+(t:ℂ)*v) := continuous_ofReal.add continuous_const
    exact ((spatialGraphProjection 0 1).continuous.continuousAt.comp ((h x).continuousAt.comp_of_eq shift.continuousAt rfl)).continuousWithinAt
  have speed : ∀ᶠ t : ℝ in atTop, ∀ x : ℝ, HasDerivAt (W x) (D x t) t := by
    filter_upwards [data] with t h
    intro x
    have line : HasDerivAt (w x) v t := by
      simpa [w] using! ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const v).const_add (x:ℂ)
    change HasDerivAt (W x) ((conj (v / g x t) - v * g x t)/2) t
    rw [← weierstrass_horizontal_velocity (g x t) v]
    exact (spatialGraphProjection 0 1).hasFDerivAt.comp_hasDerivAt t ((h x).comp_hasDerivAt t line)
  have fac (x t : ℝ) (hp : 0<t) : g x t=(↑(t^m*Real.exp (ρ*t)):ℂ)*A (t⁻¹,x) :=
    weighted_strip_gauss_factor m c v realDir B x t hp
  have conclusion : ∀ L : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x∈K, L<‖W x t‖ ∧ 0 < inner ℝ (W x t) (D x t) := by
    rcases lt_or_gt_of_ne non with neg|pos
    · let J (x t : ℝ) := (conj (g x t))⁻¹
      let a (s : ℝ × ℝ) := (conj (A s))⁻¹
      have ca (x : ℝ) : ContinuousAt a (0,x) ∧ a (0,x)≠0 := by
        have nc := (map_ne_zero conj).mpr (reg x).2
        exact ⟨(continuous_conj.continuousAt.comp (reg x).1).inv₀ nc,inv_ne_zero nc⟩
      have same (x t : ℝ) : (conj (v/J x t)-v*J x t)/2=D x t := by
        simp [J,D,div_eq_mul_inv,imag]
        ring
      have normalized : ∀ᶠ t : ℝ in atTop, ∀ x∈K,
          J x t=(↑(t^(-m)*Real.exp ((-ρ)*t)):ℂ)*a (t⁻¹,x) ∧
            HasDerivAt (W x) ((conj (v/J x t)-v*J x t)/2) t := by
        filter_upwards [speed,eventually_gt_atTop (0:ℝ)] with t dt hp
        intro x _
        refine ⟨?_,(same x t) ▸ dt x⟩
        dsimp only [J,a]
        rw [fac x t hp]
        simp only [map_mul,conj_ofReal,mul_inv_rev,zpow_neg,neg_mul,Real.exp_neg,ofReal_mul,ofReal_inv]
        ring
      intro L
      simpa only [same] using growing_gauss_strip_radial hk vn imag (real_power_scale_to_infinity (-m) (neg_pos.mpr neg))
        (fun x _ => ca x) start normalized L
    · apply growing_gauss_strip_radial hk vn imag (real_power_scale_to_infinity m pos) (fun x _ => reg x) start
      filter_upwards [speed,eventually_gt_atTop (0:ℝ)] with t dt hp x _
      exact ⟨fac x t hp,dt x⟩
  intro L
  filter_upwards [conclusion L,speed] with t positions dt x hx
  rw [(dt x).deriv]
  exact positions x hx

end TwoAxisHelicoid
