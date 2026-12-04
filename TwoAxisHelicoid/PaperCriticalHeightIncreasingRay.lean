import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.LocalPower
import Mathlib.Analysis.Complex.Polynomial.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Complex Topology
open scoped Topology

/-- Even at a ramification point, one genuine local arc keeps the real
part fixed and moves the imaginary part to either prescribed side. -/
theorem analytic_height_has_signed_level_ray {f : ℂ → ℂ} {c : ℂ}
    (an : AnalyticAt ℂ f c) (non : ¬ ∀ᶠ z in 𝓝 c, f z = f c) (s : ℝ) :
    ∃ (γ : ℝ → ℂ) (δ : ℝ) (k : ℕ), γ 0 = c ∧ δ > 0 ∧ k > 0 ∧ ContinuousOn γ (ball 0 δ) ∧
      ∀ t∈ball 0 δ, (f (γ t)).re = (f c).re ∧ (f (γ t)).im = (f c).im + s*t^k := by
  obtain ⟨k,e,kp,ec,ez,_,_,model⟩ := exists_local_homeomorph_pow_of_analytic an non
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq ((s : ℂ)*I) kp
  let h := fun t : ℝ => (t : ℂ)*b
  have h0 : h 0 = e c := by simp [h,ez]
  have hc : Continuous h := continuous_ofReal.mul continuous_const
  have near := hc.continuousAt.preimage_mem_nhds (h0.symm ▸ e.open_target.mem_nhds (e.map_source ec))
  obtain ⟨δ,dp,sub⟩ := Metric.mem_nhds_iff.mp near
  let γ := e.symm ∘ h
  have base : γ 0 = c := (congrArg e.symm h0).trans (e.left_inv ec)
  refine ⟨γ,δ,k,base,dp,kp,e.continuousOn_symm.comp hc.continuousOn sub,?_⟩
  intro t ht
  have inside : γ t ∈ e.source := e.map_target (sub ht)
  have eq : f (γ t) = f c + ((t^k*s : ℝ) : ℂ)*I := by
    rw [model _ inside, show e (γ t) = h t from e.right_inv (sub ht)]
    simp only [h,mul_pow,hb,←mul_assoc,ofReal_mul,ofReal_pow]
  rw [eq]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero,mul_comm,and_self]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_height_has_signed_level_ray
