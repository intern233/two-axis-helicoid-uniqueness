import TwoAxisHelicoid.PaperQuadraticHomogeneousCorrectionsToAnEmbeddedSpatialPoleAreContinuouslyDifferentiable
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ComplexConjugate

private theorem dslope_at_origin_is_analytic {f : ℂ → ℂ} (an : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  let U := {z | AnalyticAt ℂ f z}
  have mem : U∈𝓝 0 := an.eventually_analyticAt
  exact ((Complex.differentiableOn_dslope mem).mpr (fun z hz => hz.differentiableWithinAt)).analyticAt mem

/-- A projected meromorphic null immersion can have a lower-order
antiholomorphic pole as well as its leading holomorphic pole. A gap of two
orders suffices for the same geometric sheet collision with continuous height. -/
theorem no_embedded_multiple_pole_with_antiholomorphic_part_two_orders_lower
    {u v H : ℂ → ℂ} {h : ℂ → ℝ} (k : ℕ)
    (au : AnalyticAt ℂ u 0) (unit : u 0≠0) (av : AnalyticAt ℂ v 0)
    (v0 : v 0=0) (dv0 : deriv v 0=0)
    (measured : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z=u z/z^(k+2)+conj (v z/z^(k+2)))
    {s : Set ℂ} (hs : s∈𝓝[≠] (0:ℂ)) (hc : ContinuousOn h s) :
    ¬ InjOn (fun z => (H z,h z)) s := by
  let b := dslope (dslope v 0) 0
  have ab := dslope_at_origin_is_analytic (dslope_at_origin_is_analytic av)
  have inner : dslope v 0 0=0 := (dslope_same v 0).trans dv0
  have jet (z : ℂ) : v z=z^2*b z := by
    have a := sub_smul_dslope v 0 z
    have c := sub_smul_dslope (dslope v 0) 0 z
    simp only [v0,inner,sub_zero,smul_eq_mul] at a c
    rw [←a,←c,pow_two,mul_assoc]
  let G := fun z : ℂ => z^(k+2)/(conj z)^k
  have g0 : G 0=0 := by simp [G]
  have gSmooth : ContDiff ℝ 1 G := by
    apply quadratic_homogeneous_complex_plane_function_is_continuously_differentiable g0
    · intro z hz
      have cn : conj z≠0 := by intro e; apply hz; simpa using congrArg (starRingEnd ℂ) e
      have ac : AnalyticAt ℂ (fun w : ℂ => (w^k)⁻¹) (conj z) := (analyticAt_id.pow k).inv (pow_ne_zero k cn)
      have invD := ((ac.contDiffAt : ContDiffAt ℂ 1 _ _).restrict_scalars ℝ).comp z Complex.conjCLE.contDiff.contDiffAt
      simpa only [G,div_eq_mul_inv] using! (contDiffAt_id (𝕜:=ℝ) (x:=z) (n:=1)).pow (k+2) |>.mul invD
    · intro t ht z
      change ((t:ℂ)*z)^(k+2)/conj ((t:ℂ)*z)^k=((t^2:ℝ):ℂ)*(z^(k+2)/conj z^k)
      rw [map_mul,Complex.conj_ofReal,Complex.ofReal_pow,mul_pow,mul_pow,pow_add]
      have tn : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
      by_cases zz : z=0
      · simp [zz]
      · field_simp
  let A := fun z => u z+G z*conj (b z)
  have ar : ContDiffAt ℝ 1 A 0 := ((au.contDiffAt : ContDiffAt ℂ 1 u 0).restrict_scalars ℝ).add
    (gSmooth.contDiffAt.mul (Complex.conjCLE.contDiff.contDiffAt.comp _ ((ab.contDiffAt : ContDiffAt ℂ 1 b 0).restrict_scalars ℝ)))
  apply not_injOn_spatial_unit_pole (m:=k+2) (by omega) ar (by simpa [A,g0] using unit) _ hs hc
  filter_upwards [measured,self_mem_nhdsWithin] with z eq nz
  have zn : z≠0 := nz
  have cn : conj z≠0 := by intro e; apply zn; simpa using congrArg (starRingEnd ℂ) e
  rw [eq,jet,map_div₀,map_mul,map_pow,map_pow]
  dsimp only [A,G]
  rw [pow_add (conj z) k 2]
  field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_embedded_multiple_pole_with_antiholomorphic_part_two_orders_lower
