import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Order.Lattice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped Topology RealInnerProductSpace NNReal Interval

/-- Normal control strictly between two planes bounds the variation of height clipped
to that closed interval. The curve can have arbitrary behavior outside the slab. -/
theorem doubly_clipped_height_variation_of_unoriented_normals
    {u w:ℝ}(uw:u≤w)(Z:ℝ→E3)(v:ℝ→E3)(n:E3){B:ℝ≥0}(lip:LipschitzWith B Z){ε:ℝ}(ep:0≤ε)
    (perp:∀t∈Icc (0:ℝ) 1,DifferentiableAt ℝ Z t→inner ℝ (v t) (deriv Z t)=0)
    (gauss:∀t∈Icc (0:ℝ) 1,u< inner ℝ n (Z t)→inner ℝ n (Z t)<w→‖v t-n‖≤ε ∨ ‖v t+n‖≤ε):
    |min (max (inner ℝ n (Z 1)) u) w-min (max (inner ℝ n (Z 0)) u) w|≤ε*(B:ℝ):=by
  let h:ℝ→ℝ:=fun t=>inner ℝ n (Z t)
  let H:ℝ→ℝ:=fun t=>min (max (h t) u) w
  have lh:LipschitzWith (‖innerSL ℝ n‖₊*B) h:=(innerSL ℝ n).lipschitzWith.comp lip
  have upper:LipschitzWith 1 (fun x:ℝ=>min x w):=LipschitzWith.of_dist_le_mul (by
    intro x y
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using norm_inf_sub_inf_le_norm x y w)
  have lH:LipschitzWith (1*(1*(‖innerSL ℝ n‖₊*B))) H:=upper.comp ((lipschitzWith_sup_right u).comp lh)
  have ac:AbsolutelyContinuousOnInterval H 0 1:=lH.lipschitzOnWith.absolutelyContinuousOnInterval
  have bound:∀ᵐ t:ℝ,t∈Ι (0:ℝ) 1→‖deriv H t‖≤ε*(B:ℝ):=by
    filter_upwards [lip.ae_differentiableAt] with t dt it
    have tt:t∈Icc (0:ℝ) 1:=Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using it)
    by_cases hi:u<h t ∧ h t<w
    · have eq:H=ᶠ[𝓝 t] h:=by
        filter_upwards [lh.continuous.continuousAt.eventually_const_lt hi.1,lh.continuous.continuousAt.eventually_lt_const hi.2] with a ha hb
        exact (congrArg (fun z:ℝ=>min z w) (max_eq_left ha.le)).trans (min_eq_left hb.le)
      have der:HasDerivAt h (inner ℝ n (deriv Z t)) t:=(innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t dt.hasDerivAt
      rw [eq.deriv_eq,der.deriv,Real.norm_eq_abs]
      have orth:=perp t tt dt
      have vel:‖deriv Z t‖≤(B:ℝ):=norm_deriv_le_of_lipschitz lip
      rcases gauss t tt hi.1 hi.2 with plus|minus
      · have dot:inner ℝ (n-v t) (deriv Z t)=inner ℝ n (deriv Z t):=by rw [inner_sub_left,orth,sub_zero]
        rw [←dot]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_rev _ _).trans_le plus) vel (norm_nonneg _) ep)
      · have dot:inner ℝ (v t+n) (deriv Z t)=inner ℝ n (deriv Z t):=by rw [inner_add_left,orth,zero_add]
        rw [←dot]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul minus vel (norm_nonneg _) ep)
    · by_cases low:h t≤u
      · have minimum:IsLocalMin H t:=Eventually.of_forall (fun a=>by
          change min (max (h t) u) w≤min (max (h a) u) w
          rw [max_eq_right low,min_eq_left uw];exact le_min (le_max_right _ _) uw)
        rw [minimum.deriv_eq_zero,norm_zero];exact mul_nonneg ep B.2
      · have high:w≤h t:=le_of_not_gt (fun tiny=>hi ⟨lt_of_not_ge low,tiny⟩)
        have maximum:IsLocalMax H t:=Eventually.of_forall (fun a=>by
          change min (max (h a) u) w≤min (max (h t) u) w
          rw [min_eq_right (high.trans (le_max_left _ _))];exact min_le_right _ _)
        rw [maximum.deriv_eq_zero,norm_zero];exact mul_nonneg ep B.2
  have total:=intervalIntegral.norm_integral_le_of_norm_le_const_ae bound
  rw [ac.integral_deriv_eq_sub,Real.norm_eq_abs] at total
  simpa only [sub_zero,abs_one,mul_one] using total


end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.doubly_clipped_height_variation_of_unoriented_normals
