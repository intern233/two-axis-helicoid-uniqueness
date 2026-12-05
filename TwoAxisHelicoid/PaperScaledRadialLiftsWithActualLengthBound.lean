import TwoAxisHelicoid.PaperFiniteVariationOfDifferentiablePhysicalArcs
import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.MinimalNormalRadialLifts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology unitInterval NNReal ENNReal RealInnerProductSpace
theorem original_surface_scaled_radial_lifts_with_variation
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a)(p:s.carrier){T:ℝ}(tp:0<T):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun q=>a • X q
    ∃F:E3→ℝ→s.carrier,(∀u,F u 0=p) ∧ ContinuousOn (fun u=>F u 1) (ball 0 T) ∧
      (∀u t,t∈Icc (0:ℝ) 1→HasDerivAt (Y ∘ F u) (normalPlaneLift (N (X p)) (N (X (F u t))) u) t) ∧
      ∀u∈ball 0 T,Continuous (fun t:unitInterval=>F u t) ∧
        eVariationOn (fun t:unitInterval=>Y (F u t)) univ≤ENNReal.ofReal (4*T) ∧
        ∀t:unitInterval,dist (Y (F u t)) (Y p)≤4*T:=by
  intro X Y
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨Γ,root,der,travel,endpoint⟩:=minimal_normal_radial_lifts s.closedEmbedding s.regular_charts s.minimal nc unit orth p (mul_pos (inv_pos.mpr ap) tp)
  let F:=fun (u:E3)=>Γ (a⁻¹ • u)
  have f0(u:E3):F u 0=p:=root _
  have fc:ContinuousOn (fun u=>F u 1) (ball 0 T):=by
    apply endpoint.comp (continuous_id.const_smul a⁻¹).continuousOn
    intro v hv
    change a⁻¹ • v ∈ ball 0 (a⁻¹*T)
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ap.le)]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) (inv_pos.mpr ap)
  have fd(u:E3)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (Y ∘ F u) (normalPlaneLift (N (X p)) (N (X (F u t))) u) t:=by
    have h:HasDerivAt (X ∘ F u) ((normalPlaneLift (N (X p)) (N (X (F u t)))) (a⁻¹ • u)) t:=der _ _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have raw:=h.const_smul a
    rw [map_smul,smul_smul,mul_inv_cancel₀ ap.ne',one_smul] at raw
    exact raw
  refine ⟨F,f0,fc,fd,?_⟩
  intro u hu
  let K:ℝ≥0:=⟨4*T,by positivity⟩
  have emb:IsEmbedding Y:=(Homeomorph.smulOfNeZero a ap.ne').isEmbedding.comp
      (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
  have cc:ContinuousOn (F u) (Icc (0:ℝ) 1):=fun t ht=>(emb.isInducing.continuousAt_iff.mpr (fd u t ht).continuousAt).continuousWithinAt
  have speed(t:ℝ):‖normalPlaneLift (N (X p)) (N (X (F u t))) u‖≤(K:ℝ):=
    ((normalPlaneLift (N (X p)) (N (X (F u t)))).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le (unit p) (unit _)) (norm_nonneg u)).trans
        (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by norm_num)))
  have len:=unit_interval_trace_variation_le_of_bounded_derivative (B:=K) (fd u) (fun t _=>speed t)
  refine ⟨continuousOn_iff_continuous_domRestrict.mp cc,?_,?_⟩
  · exact len.trans_eq (by change (K:ℝ≥0∞)=ENNReal.ofReal (K:ℝ);simp)
  · intro t
    have h:=travel (a⁻¹ • u) (t:ℝ) t.2
    change dist (X (F u t)) (X p)≤4*‖a⁻¹ • u‖*(t:ℝ) at h
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ap.le)] at h
    rw [show dist (Y (F u t)) (Y p)=a*dist (X (F u t)) (X p) from by
      change dist (a • _) (a • _)=_;rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg ap.le,dist_eq_norm]]
    apply (mul_le_mul_of_nonneg_left h ap.le).trans
    calc
      a*(4*(a⁻¹*‖u‖)*(t:ℝ))=4*‖u‖*(t:ℝ):=by field_simp
      _ ≤4*T:= (mul_le_of_le_one_right (by positivity) t.2.2).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by norm_num))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_surface_scaled_radial_lifts_with_variation
