import TwoAxisHelicoid.HelicoidFullTubeMetric
import TwoAxisHelicoid.HelicoidDistanceDifferential

/-! The actual differential of the signed-distance gradient throughout
the full open tube, with the exact factor 1/(1-|sd|) of the final paper. -/

namespace TwoAxisHelicoid
open Real Set Filter
open scoped Topology ContDiff

theorem helicoidNormalField_curve_full_bound {x : ℝ → HelicoidTubeCoordinates}
    {v : HelicoidTubeCoordinates} {τ : ℝ} (hx : HasDerivAt x v τ)
    (hy : x τ∈helicoidTubeEquiv.target) :
    ∃ n : Fin 3 → ℝ, HasDerivAt (fun t => helicoidNormalField (x t)) n τ ∧
      (1-|helicoidSignedDistance (x τ)|)^2*(∑ i, (n i)^2)≤
        ∑ i, (tubeCartesian v i)^2 := by
  obtain ⟨hi,he⟩ := helicoid_inverse_curve_differential hx hy
  have hn := standardHelicoidNormal_curve_hasDerivAt hi.fst.snd hi.snd
  refine ⟨_,hn,?_⟩
  have hs : |(helicoidTubeEquiv.symm (x τ)).1.1|<1 := helicoidTubeEquiv.map_target hy
  have h := helicoid_full_tube_normal_differential_bound
    (r := (helicoidTubeEquiv.symm (x τ)).1.2) (θ := (helicoidTubeEquiv.symm (x τ)).2)
    hs ((fderiv ℝ helicoidTubeEquiv.symm (x τ)) v).1.2
    ((fderiv ℝ helicoidTubeEquiv.symm (x τ)) v).2
    ((fderiv ℝ helicoidTubeEquiv.symm (x τ)) v).1.1
  simp_rw [congrFun he] at h
  exact h

theorem helicoidSignedDistance_full_hessian_bound {y v : HelicoidTubeCoordinates}
    (hy : y∈helicoidTubeEquiv.target) :
    (1-|helicoidSignedDistance y|)^2*
      (∑ i, (((fderiv ℝ helicoidNormalField y) v) i)^2) ≤
      ∑ i, (tubeCartesian v i)^2 := by
  have hx : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa only [one_smul,id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hm : y+(0 : ℝ) • v∈helicoidTubeEquiv.target := by simpa using hy
  obtain ⟨n,hn,hbound⟩ := helicoidNormalField_curve_full_bound hx hm
  have hd := ((helicoidNormalField_contDiffAt hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hx
  have he : (fderiv ℝ helicoidNormalField y) v=n := by simpa using hd.unique hn
  simpa only [zero_smul,add_zero,he] using hbound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.helicoidNormalField_curve_full_bound
#print axioms TwoAxisHelicoid.helicoidSignedDistance_full_hessian_bound
