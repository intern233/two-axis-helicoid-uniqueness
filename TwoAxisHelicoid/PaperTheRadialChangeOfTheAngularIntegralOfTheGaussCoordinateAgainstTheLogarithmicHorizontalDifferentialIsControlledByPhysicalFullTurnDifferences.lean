import TwoAxisHelicoid.PaperAngularIntegralsOfPulledBackHolomorphicOneFormsOnFinitePhysicalSpiralStripsChangeOnlyByTheirTwoRadialBoundaryValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology MeasureTheory
open scoped Interval ContDiff
/-- Compare the two radial values of G dW / W at the physical seam. -/
theorem normalized_holomorphic_radial_form_difference_is_controlled_by_its_three_actual_full_turn_differences
    {g₀ g₁ p₀ p₁ v₀ v₁:ℂ}{r M:ℝ}(rp:0<r)(mp:0≤M)(size:‖g₀‖≤M)
    (lo₀:r/2≤‖p₀‖)(lo₁:r/2≤‖p₁‖)(up₀:‖v₀‖≤2*r)(up₁:‖v₁‖≤2*r):
    ‖g₁/p₁*v₁-g₀/p₀*v₀‖≤4*‖g₁-g₀‖+M*(2*‖v₁-v₀‖/r+8*‖p₁-p₀‖/r):=by
  have p₀p:0<‖p₀‖:=(half_pos rp).trans_le lo₀
  have p₁p:0<‖p₁‖:=(half_pos rp).trans_le lo₁
  have p₀n:=norm_pos_iff.mp p₀p
  have p₁n:=norm_pos_iff.mp p₁p
  have ratio₀:‖v₀/p₀‖≤4:=by rw [norm_div];apply (div_le_iff₀ p₀p).mpr;linarith only [lo₀,up₀]
  have ratio₁:‖v₁/p₁‖≤4:=by rw [norm_div];apply (div_le_iff₀ p₁p).mpr;linarith only [lo₁,up₁]
  have cut(w:ℂ):‖w/p₁‖≤2*‖w‖/r:=by
    rw [norm_div,div_le_div_iff₀ p₁p rp]
    have bound:=mul_le_mul_of_nonneg_right lo₁ (norm_nonneg w)
    nlinarith only [bound]
  have delta: v₁/p₁-v₀/p₀=(v₁-v₀)/p₁+(v₀/p₀)*((p₀-p₁)/p₁):=by field_simp; ring
  have change:‖v₁/p₁-v₀/p₀‖≤2*‖v₁-v₀‖/r+8*‖p₁-p₀‖/r:=by
    rw [delta]
    apply (norm_add_le ..).trans (add_le_add (cut _) ?_)
    rw [norm_mul]
    calc
      _≤4*(2*‖p₀-p₁‖/r):=mul_le_mul ratio₀ (cut _) (norm_nonneg _) (by norm_num)
      _=8*‖p₁-p₀‖/r:=by rw [norm_sub_rev];ring
  have eq:g₁/p₁*v₁-g₀/p₀*v₀=(g₁-g₀)*(v₁/p₁)+g₀*(v₁/p₁-v₀/p₀):=by ring
  rw [eq]
  apply (norm_add_le ..).trans
  simp only [norm_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left ratio₁ (norm_nonneg _)).trans_eq (mul_comm _ _))
    (mul_le_mul size change (norm_nonneg _) mp)

/-- Integration of an exponentially small seam defect costs a bound
independent of the outer radius of the actual finite graph. -/
theorem a_uniformly_integrable_radial_seam_defect_bounds_the_angular_period_between_arbitrary_end_radii
    (u v:ℝ→ℂ){A B:ℂ}{a b C μ:ℝ}(ab:a≤b)(cp:0≤C)(mp:0<μ)
    (cu:ContinuousOn u (Icc a b))(cv:ContinuousOn v (Icc a b))
    (law:B-A=(∫x in a..b,u x)-(∫x in a..b,v x))
    (small:∀t∈Icc a b,‖u t-v t‖≤C*Real.exp (-μ*(t-a))):
    ‖B-A‖≤C/μ:=by
  let D(t:ℝ):=C*Real.exp (-μ*(t-a))
  have cd:Continuous D:=by dsimp [D];fun_prop
  have iu:IntervalIntegrable u volume a b:=cu.intervalIntegrable_of_Icc ab
  have iv:IntervalIntegrable v volume a b:=cv.intervalIntegrable_of_Icc ab
  have prim(t:ℝ):HasDerivAt (fun s:ℝ=> -(C/μ)*Real.exp (-μ*(s-a))) (D t) t:=by
    have law':=((((hasDerivAt_id t).sub_const a).const_mul (-μ)).exp).const_mul (-(C/μ))
    convert law' using 1 <;> first | rfl | dsimp [D];field_simp
  rw [law,←intervalIntegral.integral_sub iu iv]
  calc
    _≤ ∫t in a..b,D t:=intervalIntegral.norm_integral_le_of_norm_le ab (Filter.Eventually.of_forall fun t ht=>small t ⟨ht.1.le,ht.2⟩) (cd.intervalIntegrable a b)
    _= -(C/μ)*Real.exp (-μ*(b-a))- (-(C/μ)*Real.exp (-μ*(a-a))):=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _=>prim _) (cd.intervalIntegrable a b)
    _≤C/μ:=by simp only [sub_self,mul_zero,Real.exp_zero,mul_one,neg_mul,sub_neg_eq_add];exact add_le_of_nonpos_left (neg_nonpos.mpr (mul_nonneg (div_nonneg cp mp.le) (Real.exp_pos _).le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalized_holomorphic_radial_form_difference_is_controlled_by_its_three_actual_full_turn_differences
#print axioms TwoAxisHelicoid.Paper.a_uniformly_integrable_radial_seam_defect_bounds_the_angular_period_between_arbitrary_end_radii
