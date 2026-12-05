import TwoAxisHelicoid.PaperACanonicalLogarithmAtEveryMaterialProjectionPointHasGenuineLocalInverseDerivativesAndPreservesTheSignOfEveryActualDiskTransitionJacobian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_a_genuine_unwrapped_log_graph_the_small_global_horizontal_conjugate_coordinate_has_exact_differential_equal_to_the_true_cartesian_slope_tensor_applied_to_the_actual_projected_velocity
    {n:E3}(unit:‖n‖=1)(Z Y:ℂ→E3)(G A B:ℂ→ℂ)(α β:E3→ℂ)(h:ℂ→ℝ){z:ℂ}{R:ℝ}(rp:0<R)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖)
    (aa:AnalyticOnNhd ℂ A complexUnitDisk)(ab:AnalyticOnNhd ℂ B complexUnitDisk)
    (physical:∀w∈complexUnitDisk,A w=α (Z w) ∧ B w=β (Z w) ∧ concentrationPlaneProjection unit (Z w)=A w+starRingEnd ℂ (B w))
    (maps:∀t,G t∈complexUnitDisk ∧ Z (G t)=Y t)(dG:DifferentiableAt ℝ G z)(dh:DifferentiableAt ℝ h z)
    (graph:Y=ᶠ[𝓝 z] fun t=>concentrationPlaneInclusion unit (materialHorizontalLogProjection R t)+h t • n):
    let p:=materialCartesianSlopeOfLogHeight h R z
    let q:=materialHorizontalLogProjection R z
    let j:=‖fderiv ℝ Z (G z) 1‖^2*materialHorizontalDiskDet (fderiv ℝ G z)
    j≠0 ∧ DifferentiableAt ℝ (α∘Y) z ∧ DifferentiableAt ℝ (fun t=>starRingEnd ℂ (β (Y t))) z ∧
      (0<j→∀v,fderiv ℝ (fun t=>starRingEnd ℂ (β (Y t))) z v=horizontalGraphConjugateError p (v*q)) ∧
      (j<0→∀v,fderiv ℝ (α∘Y) z v=horizontalGraphConjugateError p (v*q)):=by
  let E:=materialHorizontalLogProjection R
  let Q:=materialHorizontalLogInverse R z
  let q:=E z
  let p:=materialCartesianSlopeOfLogHeight h R z
  let cg:=G∘Q
  let j:=‖fderiv ℝ Z (G z) 1‖^2*materialHorizontalDiskDet (fderiv ℝ G z)
  let jc:=‖fderiv ℝ Z (cg q) 1‖^2*materialHorizontalDiskDet (fderiv ℝ cg q)
  obtain ⟨qn,ok,ed,qd,right,left⟩:=the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative rp z
  have cq:Tendsto Q (𝓝 q) (𝓝 z):=by have oe:Q q=z:=ok;exact oe▸qd.continuousAt.tendsto
  have cart:(Y∘Q)=ᶠ[𝓝 q] fun t=>concentrationPlaneInclusion unit t+(h∘Q) t • n:=by
    filter_upwards [graph.comp_tendsto cq,right] with t ht rt
    exact ht.trans (by change concentrationPlaneInclusion unit (E (Q t))+h (Q t) • n=concentrationPlaneInclusion unit t+h (Q t) • n;rw [show E (Q t)=t from rt])
  have oe:Q q=z:=ok
  have gd:DifferentiableAt ℝ G (Q q):=by rw [oe];exact dG
  have hd:DifferentiableAt ℝ h (Q q):=by rw [oe];exact dh
  have gq:DifferentiableAt ℝ cg q:=gd.comp _ (qd.differentiableAt.restrictScalars ℝ)
  have hq:DifferentiableAt ℝ (h∘Q) q:=hd.comp _ (qd.differentiableAt.restrictScalars ℝ)
  obtain ⟨_,nn,dα,dβ,pos,neg⟩:=on_a_genuine_cartesian_minimal_graph_the_signed_small_global_horizontal_coordinate_has_exactly_the_quadratic_slope_differential unit Z (Y∘Q) cg A B α β (h∘Q) geo aa ab physical (fun t=>maps (Q t)) gq hq cart
  have jj:jc=j*‖q⁻¹‖^2:=by
    have b:=the_true_cartesian_inverse_of_log_projection_multiplies_an_actual_real_disk_jacobian_by_a_strictly_positive_norm_square G rp z dG
    change materialHorizontalDiskDet (fderiv ℝ (G∘Q) q)=materialHorizontalDiskDet (fderiv ℝ G z)*‖q⁻¹‖^2 at b
    dsimp only [jc,j,cg,Function.comp_apply]
    rw [oe,b,mul_assoc]
  have qp:0<‖q⁻¹‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero qn))
  have pull(f:ℂ→ℂ)(d:DifferentiableAt ℝ (f∘Q) q): DifferentiableAt ℝ f z ∧
      ∀v:ℂ,fderiv ℝ f z v=fderiv ℝ (f∘Q) q (v*q):=by
    have germ:f=ᶠ[𝓝 z] (f∘Q)∘E:=left.fun_comp f|>.symm
    have all:=(d.hasFDerivAt.comp z (ed.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq germ
    exact ⟨all.differentiableAt,fun v=>by rw [all.fderiv];rfl⟩
  let fa:=α∘Y
  let fb(t:ℂ):=starRingEnd ℂ (β (Y t))
  obtain ⟨ad,aformula⟩:=pull fa dα
  obtain ⟨bd,bformula⟩:=pull fb dβ
  refine ⟨?_,ad,bd,?_,?_⟩
  · intro h0
    change j=0 at h0
    apply nn
    change jc=0
    rw [jj,h0,zero_mul]
  · intro hp v
    exact (bformula v).trans (pos (show 0<jc by rw [jj];exact mul_pos hp qp) _)
  · intro hn v
    exact (aformula v).trans (neg (show jc<0 by rw [jj];exact mul_neg_of_neg_of_pos hn qp) _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_genuine_unwrapped_log_graph_the_small_global_horizontal_conjugate_coordinate_has_exact_differential_equal_to_the_true_cartesian_slope_tensor_applied_to_the_actual_projected_velocity
