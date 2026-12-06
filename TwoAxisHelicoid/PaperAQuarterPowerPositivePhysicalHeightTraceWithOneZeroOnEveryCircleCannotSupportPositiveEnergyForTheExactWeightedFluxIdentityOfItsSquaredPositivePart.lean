import TwoAxisHelicoid.PaperOnEveryFullPhysicalCircleWithOneZeroTheTrueWeightedRadialHeightFluxIsBoundedByTheCompleteAngularAndRadialEnergyUniformlyInTheZeroAngle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory
open scoped Topology Interval

/-- On logarithmic radii a true positive energy whose logarithmic derivative
has a fixed lower bound cannot obey any smaller upper growth exponent. -/
theorem a_positive_radial_energy_with_lower_logarithmic_derivative_exceeding_its_upper_exponential_growth_rate_is_impossible
    (E d:ℝ→ℝ){x₀ α β C:ℝ}(gap:β<α)(positive:0<E x₀)
    (der:∀x≥x₀,HasDerivAt E (d x) x)(growth:∀x≥x₀,α*E x≤d x)
    (upper:∀x≥x₀,E x≤C*Real.exp (β*x)):False:=by
  let F:=fun x=>E x*Real.exp (-(α*x))
  have df (x:ℝ)(hx:x₀≤x):HasDerivAt F ((d x-α*E x)*Real.exp (-(α*x))) x:=by
    have da:HasDerivAt (fun t:ℝ=> -(α*t)) (-α) x:=by
      have f:HasDerivAt (fun t:ℝ=>α*t) α x:=by simpa only [mul_one] using (hasDerivAt_id' x).const_mul α
      exact f.neg
    have ex:HasDerivAt (fun t:ℝ=>Real.exp (-(α*t))) (Real.exp (-(α*x))*(-α)) x:=(Real.hasDerivAt_exp _).comp x da
    have eq:(d x-α*E x)*Real.exp (-(α*x))=d x*Real.exp (-(α*x))+E x*(Real.exp (-(α*x))*(-α)):=by ring
    rw [eq];exact (der x hx).mul ex
  have mon:MonotoneOn F (Ici x₀):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x=>(d x-α*E x)*Real.exp (-(α*x))) (convex_Ici _)
    · exact fun x hx=>(df x hx).continuousAt.continuousWithinAt
    · exact fun x hx=>(df x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx=>mul_nonneg (sub_nonneg.mpr (growth x (interior_subset hx))) (Real.exp_pos _).le
  have lower:0<F x₀:=mul_pos positive (Real.exp_pos _)
  have lim:Tendsto (fun x:ℝ=>C*Real.exp (-((α-β)*x))) atTop (𝓝 0):=by
    have inc:Tendsto (fun x:ℝ=>(α-β)*x) atTop atTop:=tendsto_id.const_mul_atTop (sub_pos.mpr gap)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp inc).const_mul C
  obtain ⟨x,hx,close⟩:=((eventually_ge_atTop x₀).and ((tendsto_order.mp lim).2 _ lower)).exists
  have le:=mon (show x₀∈Ici x₀ from mem_Ici.mpr le_rfl) hx hx
  have ub:=mul_le_mul_of_nonneg_right (upper x hx) (Real.exp_pos (-(α*x))).le
  change F x₀≤E x*Real.exp (-(α*x)) at le
  rw [mul_assoc,←Real.exp_add,show β*x+-(α*x)=-((α-β)*x) by ring] at ub
  linarith only [le,ub,close]

/-- Here the flux and the logarithmic radial derivative of the total
Dirichlet energy are actual circle integrals of the indicated fields.
The three-quarter coefficients are those of the squared positive part. -/
theorem a_positive_energy_for_the_squared_height_cutoff_with_exact_radial_flux_and_a_zero_on_each_physical_circle_cannot_grow_at_most_like_the_physical_radius
    (E d:ℝ→ℝ)(v vθ vx w:ℝ→ℝ→ℝ){x₀ C:ℝ}(pos:0<E x₀)
    (de:∀x≥x₀,HasDerivAt E (d x) x)(ub:∀x≥x₀,E x≤C*Real.exp x)
    (per:∀x≥x₀,Periodic (v x) (2*Real.pi))(dd:∀x≥x₀,∀t,HasDerivAt (v x) (vθ x t) t)
    (cd:∀x≥x₀,Continuous (vθ x))(cut:∀x≥x₀,∃t,v x t=0)
    (cup:∀x≥x₀,ContinuousOn (vx x) (Icc 0 (2*Real.pi)) ∧ ContinuousOn (w x) (Icc 0 (2*Real.pi)))
    (ell:∀x≥x₀,∀t∈Icc (0:ℝ) (2*Real.pi),(5/6:ℝ)≤w x t ∧ w x t≤1)
    (flux:∀x≥x₀,3*E x≤2*(∫t in 0..2*Real.pi,w x t*v x t*vx x t))
    (circle:∀x≥x₀,(∫t in 0..2*Real.pi,w x t*((vθ x t)^2+(vx x t)^2))≤d x):False:=by
  apply a_positive_radial_energy_with_lower_logarithmic_derivative_exceeding_its_upper_exponential_growth_rate_is_impossible E d (α:=5/4) (β:=1) (C:=C) (by norm_num) pos de _ (fun x hx=>by simpa only [one_mul] using ub x hx)
  intro x hx
  have h:=on_a_complete_circle_with_one_zero_the_weighted_radial_flux_is_at_most_the_full_weighted_dirichlet_energy_divided_by_the_minimum_conductivity (v x) (vθ x) (vx x) (w x) (m:=5/6) (by norm_num) (per x hx) (dd x hx) (cd x hx) (cut x hx) (cup x hx).1 (cup x hx).2 (ell x hx)
  linarith only [h,flux x hx,circle x hx]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_energy_for_the_squared_height_cutoff_with_exact_radial_flux_and_a_zero_on_each_physical_circle_cannot_grow_at_most_like_the_physical_radius
