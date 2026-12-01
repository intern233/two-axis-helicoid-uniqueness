import TwoAxisHelicoid.PaperNormalParameters
import TwoAxisHelicoid.PaperGraphAxisZero
import TwoAxisHelicoid.HorizontalNormalTilt

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Real Set Function Filter Topology Metric Bornology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The literal signed-pitch reference normal on the vertical axis. -/
theorem helicoidNormal_on_axis {p:ℝ} (hp:p≠0) (θ:ℝ) :
    helicoidNormal p (0,θ)=axisReferenceNormal (Real.sign p) θ := by
  rcases hp.lt_or_gt with hn|hp
  · ext j
    fin_cases j <;> simp [helicoidNormal,axisReferenceNormal,Real.sign_of_neg hn,
      Real.sqrt_sq_eq_abs,abs_of_neg hn] <;> field_simp
  · ext j
    fin_cases j <;> simp [helicoidNormal,axisReferenceNormal,Real.sign_of_pos hp,
      Real.sqrt_sq_eq_abs,abs_of_pos hp] <;> field_simp

theorem helicoidMap_on_axis {p:ℝ} (hp:p≠0) (s:ℝ) :
    helicoidMap p (0,s/p)=coordinateToEuclidean ![0,0,s] := by
  apply congrArg coordinateToEuclidean
  ext j
  fin_cases j <;> simp
  field_simp

/-- On a zero of the actual original graph at the vertical axis, its
radial derivative is a true tangent vector of M; hence the given normal
is perpendicular to the explicitly tilted radial reference vector. -/
theorem paper_axis_graph_radial_normal {M K:Set E3} {W:Set (ℝ × ℝ)}
    {u:ℝ × ℝ → ℝ} {p s:ℝ} (hp:p≠0)
    (graph:OriginalGraphWitness M p K W u) (hM:IsEmbeddedMinimalPuncturedTorus M)
    {N:E3 → E3} {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1)
    (inside:(0,s/p)∈W) (zero:u (0,s/p)=0) :
    ⟪helicoidRadialVector (s/p)+fderiv ℝ u (0,s/p) (1,0) •
      axisReferenceNormal (Real.sign p) (s/p),N (coordinateToEuclidean ![0,0,s])⟫=0 := by
  let b:ℝ × ℝ:=(0,s/p)
  let Ξ:=fun q:ℝ × ℝ => helicoidMap p q+u q • helicoidNormal p q
  have du:HasFDerivAt u (fderiv ℝ u b) b:=
    (graph.2.2.2.2.1.contDiffAt (graph.2.2.1.mem_nhds inside)).differentiableAt (by simp) |>.hasFDerivAt
  have line:HasDerivAt (fun r:ℝ => (r,s/p)) (1,0) 0:=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (s/p))
  have duLine:=du.comp_hasDerivAt 0 line
  have dnLine:=((helicoidNormal_contDiff hp).differentiable (by simp) b).hasFDerivAt.comp_hasDerivAt 0 line
  have dx:HasDerivAt (fun r:ℝ => Ξ (r,s/p))
      (helicoidRadialVector (s/p)+fderiv ℝ u b (1,0) • helicoidNormal p b) 0 := by
    convert! (helicoidMap_radial_hasDerivAt p 0 (s/p)).add (duLine.smul dnLine) using 1
    simp only [b,Function.comp_apply,zero,zero_smul,zero_add]
  have maps:∀ᶠ r:ℝ in 𝓝 0,Ξ (r,s/p)∈M := by
    have near:=((continuous_id.prodMk continuous_const).continuousAt (x:=0)).eventually
      (graph.2.2.1.mem_nhds inside)
    filter_upwards [near] with r hr
    obtain ⟨e,he⟩:=graph.2.2.2.2.2.1
    rw [show Ξ (r,s/p)=(e ⟨(r,s/p),hr⟩:E3) from (he ⟨_,hr⟩).symm]
    exact (e ⟨_,hr⟩).property.1
  have h:=paper_parameter_normal hM hS normal unit dx.hasFDerivAt maps 1
  have value:Ξ (0,s/p)=coordinateToEuclidean ![0,0,s] := by
    simp only [Ξ,zero,zero_smul,add_zero,helicoidMap_on_axis hp]
  rw [value] at h
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] at h
  simpa only [b,helicoidNormal_on_axis hp] using h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidNormal_on_axis
#print axioms TwoAxisHelicoid.Paper.paper_axis_graph_radial_normal
