import Mathlib.Analysis.Complex.OpenMapping
import TwoAxisHelicoid.PuncturedDiskPolygon
import TwoAxisHelicoid.AntiholomorphicPunctureGerm
import TwoAxisHelicoid.SimplePoleInfinity
import Mathlib.Analysis.Meromorphic.Order

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology Metric Bornology
open scoped Topology ComplexConjugate

theorem constant_of_zero_real_part_on_puncture {D : ℂ → ℂ}
    (an : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ D z)
    (re : ∀ᶠ z in 𝓝[≠] (0:ℂ), (D z).re=0) :
    ∃ b : ℝ, ∀ᶠ z in 𝓝[≠] (0:ℂ), D z=I*b := by
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhdsWithin_iff.mp (an.and re)
  let U := ball (0:ℂ) r \ {0}
  have op : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have conn : IsPreconnected U := complex_ball_diff_finite_isPreconnected 0 rp (finite_singleton 0)
  have hU : U ∈ 𝓝[≠] (0:ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ rp)) self_mem_nhdsWithin
  have hol : AnalyticOnNhd ℂ D U := (show DifferentiableOn ℂ D U from fun _ hw => (sub hw).1.differentiableWithinAt).analyticOnNhd op
  obtain ⟨b,eq⟩ := hol.eq_re_add_const_mul_I_of_re_eq_const (c₀:=0) (fun _ hw => (sub hw).2) op
    ⟨(show ∀ᶠ v in 𝓝[≠] (0:ℂ), v∈U from hU).exists,conn⟩
  exact ⟨b,Filter.mem_of_superset hU (fun z hz => by change D z=I*b; simpa only [ofReal_zero,zero_add,mul_comm] using eq z hz)⟩

/-- In a puncture chart, an antiholomorphic symmetry preserving the physical
height sends a complex primitive of that height to its conjugate plus a
single purely imaginary constant on the whole deleted end. -/
theorem height_schwarz_imaginary_constant {W v : ℂ → ℂ}
    (wh : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ W z)
    (va : AnalyticAt ℂ v 0) (vt : Tendsto v (𝓝[≠] (0:ℂ)) (𝓝[≠] 0))
    (height : ∀ᶠ z in 𝓝[≠] (0:ℂ), (W (v z)).re = (W (conj z)).re) :
    ∃ b : ℝ, ∀ᶠ z in 𝓝[≠] (0:ℂ), W (v z)=conj (W (conj z))+I*b := by
  let D (z : ℂ) := W (v z)-conj (W (conj z))
  have an : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ D z := by
    filter_upwards [vt.eventually wh,conjugation_tendsto_punctured_origin.eventually wh,
      va.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z a b c
    have ax := reflected_analytic_germ b
    rw [starRingEnd_self_apply] at ax
    exact (a.comp c).differentiableAt.sub ax.differentiableAt
  have re : ∀ᶠ z in 𝓝[≠] (0:ℂ), (D z).re=0 := height.mono fun z eq => by simp [D,eq]
  obtain ⟨b,same⟩ := constant_of_zero_real_part_on_puncture an re
  refine ⟨b,same.mono ?_⟩
  intro z hz
  change W (v z)-conj (W (conj z))=I*b at hz
  linear_combination hz

end TwoAxisHelicoid.Paper
