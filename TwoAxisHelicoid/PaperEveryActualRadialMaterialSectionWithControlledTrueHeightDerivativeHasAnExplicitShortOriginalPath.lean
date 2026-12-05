import TwoAxisHelicoid.PaperBothGenuineOppositeMaterialSheetsHaveAUniformTrueRadialHeightDerivativeOnTheSameMacroscopicInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal

/-- A speed estimate for a genuine continuous material section gives a
short path on the original surface with its actual ambient speed. -/
theorem a_true_radial_graph_with_a_height_derivative_bound_connects_any_two_radii_by_a_material_short_path
    {M:Type*}[TopologicalSpace M]{X:M→E3}{p:ℝ→M}{h:ℝ→ℝ}
    {A B c:ℝ}(order:A≤B)(cp:ContinuousOn p (Icc A B))
    {b d m:E3}(du:‖d‖=1)(mu:‖m‖=1)
    (project:∀t∈Icc A B,X (p t)=b+t • d+h t • m)
    (cn:0≤c)(heights:∀t∈Icc A B,DifferentiableAt ℝ h t ∧ |deriv h t|≤c) :
    HasShortPhysicalPath X (p A) (p B) ((1+c)*(B-A)) := by
  let t:=fun k:unitInterval=>A+(k:ℝ)*(B-A)
  have inc(k:unitInterval):t k∈Icc A B:=by
    dsimp [t];constructor
    · linarith only [mul_nonneg k.2.1 (sub_nonneg.mpr order)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr k.2.2) (sub_nonneg.mpr order)]
  have t0:t 0=A:=by simp [t]
  have t1:t 1=B:=by simp [t]
  have ct:Continuous t:=continuous_const.add (continuous_subtype_val.mul continuous_const)
  have cp':Continuous (p ∘ t):=cp.comp_continuous ct inc
  let γ:Path (p A) (p B):=⟨⟨p ∘ t,cp'⟩,congrArg p t0,congrArg p t1⟩
  let Y:=fun t:ℝ=>b+t • d+h t • m
  have spatial(k l:unitInterval):‖Y (t k)-Y (t l)‖≤(1+c)*‖t k-t l‖:=by
    have hd:‖h (t k)-h (t l)‖≤c*‖t k-t l‖:=(convex_Icc A B).norm_image_sub_le_of_norm_deriv_le (fun v hv=>(heights v hv).1)
      (fun v hv=>(heights v hv).2) (inc l) (inc k)
    have eq:Y (t k)-Y (t l)=(t k-t l) • d+(h (t k)-h (t l)) • m:=by dsimp only [Y];rw [sub_smul,sub_smul];abel
    rw [eq]
    have bound:=norm_add_le ((t k-t l) • d) ((h (t k)-h (t l)) • m)
    rw [norm_smul,norm_smul,du,mu,mul_one,mul_one] at bound
    linarith only [bound,hd]
  have bd:0≤(1+c)*(B-A):=mul_nonneg (by linarith) (sub_nonneg.mpr order)
  refine ⟨γ,⟨_,bd⟩,le_rfl,LipschitzWith.of_dist_le_mul ?_⟩
  intro k l
  change dist (X (p (t k))) (X (p (t l)))≤((1+c)*(B-A))*dist k l
  rw [project _ (inc k),project _ (inc l),dist_eq_norm]
  have diff:=spatial k l
  change ‖Y (t k)-Y (t l)‖≤_
  have eq:‖t k-t l‖=(B-A)*dist k l:=by
    change |(A+(k:ℝ)*(B-A))-(A+(l:ℝ)*(B-A))|=(B-A)*|(k:ℝ)-(l:ℝ)|
    rw [show (A+(k:ℝ)*(B-A))-(A+(l:ℝ)*(B-A))=(B-A)*((k:ℝ)-(l:ℝ)) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr order)]
  rw [eq,←mul_assoc] at diff
  exact diff
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_radial_graph_with_a_height_derivative_bound_connects_any_two_radii_by_a_material_short_path
