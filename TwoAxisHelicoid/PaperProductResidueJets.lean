import TwoAxisHelicoid.CompactCurveSinglePunctureResidue
import TwoAxisHelicoid.ReflectedPuncturePrimitives
import TwoAxisHelicoid.PunctureCircleResidue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Obtain the finite residue pairing from the actual products of analytic Laurent
germs. Compactness annihilates this computed form on global one-pole differentials. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric MeasureTheory Topology
open scoped Topology ContDiff Manifold

/-- Taylor coefficient with the factorial normalization used in Laurent products. -/
def spinTaylorCoefficient (A : ℂ → ℂ) (i : ℕ) : ℂ :=
  iteratedDeriv i A 0 / (i.factorial : ℂ)

theorem bounded_pole_puncture_residue (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (n : ℕ) :
    HasPunctureResidue (fun z => A z / z^(n+1)) (spinTaylorCoefficient A n) := by
  have locally := hA.eventually_analyticAt
  have hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ (fun z => A z / z^(n+1)) z := by
    filter_upwards [locally.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz nz
    exact hz.differentiableAt.div (differentiableAt_id.pow _) (pow_ne_zero _ nz)
  obtain ⟨c,hc⟩ := exists_puncture_residue hol
  obtain ⟨R,hR,circle⟩ := hc.small_circle_integrals hol
  obtain ⟨D,hD,diff⟩ := Metric.mem_nhds_iff.mp locally
  let r := min D R / 2
  have pos : 0 < r := half_pos (lt_min hD hR)
  have smallD : r < D := (half_lt_self (lt_min hD hR)).trans_le (min_le_left _ _)
  have smallR : r < R := (half_lt_self (lt_min hD hR)).trans_le (min_le_right _ _)
  have analytic : DifferentiableOn ℂ A (closedBall 0 r) := fun z hz =>
    (diff ((closedBall_subset_ball smallD) hz)).differentiableAt.differentiableWithinAt
  have circleA := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul pos n analytic
  have cauchy : (∮ z in C(0,r), A z/z^(n+1)) = (2*(Real.pi:ℂ)*I / (n.factorial:ℂ)) * iteratedDeriv n A 0 := by
    simpa only [sub_zero,smul_eq_mul,one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using circleA
  have eq := (circle r ⟨pos,smallR⟩).symm.trans cauchy
  have val : c = spinTaylorCoefficient A n := by
    apply mul_right_cancel₀ (show (2*(Real.pi:ℂ)*I) ≠ 0 from Complex.two_pi_I_ne_zero)
    unfold spinTaylorCoefficient
    exact eq.trans (by ring)
  exact val ▸ hc

/-- A pole of known finite bound detects precisely the anti-diagonal of the two
coefficient lists in its product, even if the true pole order is lower. -/
theorem product_germ_puncture_residue (A B : ℂ → ℂ)
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (n : ℕ) :
    HasPunctureResidue (fun z => A z * B z / z^(n+1))
      (∑ i ∈ Finset.range (n+1), spinTaylorCoefficient A i * spinTaylorCoefficient B (n-i)) := by
  have product := bounded_pole_puncture_residue (A*B) (hA.mul hB) n
  have coeff : spinTaylorCoefficient (A*B) n =
      ∑ i ∈ Finset.range (n+1), spinTaylorCoefficient A i * spinTaylorCoefficient B (n-i) := by
    unfold spinTaylorCoefficient
    rw [iteratedDeriv_mul (n:=n) hA.contDiffAt hB.contDiffAt,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have count : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n-i).factorial : ℂ) = (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hi' : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have hj : ((n-i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n-i).factorial_ne_zero
    field_simp [hn,hi',hj]
    linear_combination (iteratedDeriv i A 0 * iteratedDeriv (n-i) B 0) * count
  exact coeff ▸ product

/-- The finite Taylor pairing computed from an actual global squared-spin product
is zero when the form is holomorphic away from this point. -/
theorem compact_single_pole_product_jet_isotropic
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {p : Y}
    (a : OpenPartialHomeomorph Y ℂ → ℂ → ℂ)
    (hol : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y, ∀ z∈e.target, e.symm z ≠ p → AnalyticAt ℂ (a e) z)
    (law : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y, ∀ d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y,
      ∀ z ∈ (e.symm.trans d).source, e.symm z ≠ p →
        a e z = a d ((e.symm.trans d) z) * deriv (e.symm.trans d) z)
    {d : OpenPartialHomeomorph Y ℂ} (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (hp : p ∈ d.source) (center : d p = 0)
    (A B : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (n : ℕ)
    (localProduct : (fun z => A z * B z / z^(n+1)) =ᶠ[𝓝[≠] (0:ℂ)] a d) :
    ∑ i ∈ Finset.range (n+1), spinTaylorCoefficient A i * spinTaylorCoefficient B (n-i) = 0 :=
  compact_curve_single_puncture_residue_zero a hol law hd hp center
    ((product_germ_puncture_residue A B hA hB n).congr localProduct)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_pole_puncture_residue
#print axioms TwoAxisHelicoid.Paper.product_germ_puncture_residue
#print axioms TwoAxisHelicoid.Paper.compact_single_pole_product_jet_isotropic
