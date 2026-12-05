import TwoAxisHelicoid.SublinearSeparationLogFlux
import TwoAxisHelicoid.PaperParabolicSeparationOperator
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem a_height_germ_in_exponential_projection_coordinates_has_the_exact_first_and_mixed_second_logarithmic_derivatives_of_its_cartesian_branch
    {u v:ℂ→ℝ}{a:ℂ}(sv:ContDiffAt ℝ ∞ v 0)
    (germ:u=ᶠ[𝓝 a] fun z=>v (Complex.exp z-Complex.exp a)):
    (∀b:ℂ,fderiv ℝ u a b=fderiv ℝ v 0 (b*Complex.exp a)) ∧
    ∀b c:ℂ,fderiv ℝ (fun z=>fderiv ℝ u z c) a b=
      fderiv ℝ (fderiv ℝ v) 0 (b*Complex.exp a) (c*Complex.exp a)+
      fderiv ℝ v 0 (c*(b*Complex.exp a)):=by
  let e:ℂ→ℂ:=fun z=>Complex.exp z-Complex.exp a
  have ea:e a=0:=sub_self _
  have de(z:ℂ):HasFDerivAt e (sublinearSepExpDeriv z) z:=(sublinear_sep_exp_hasFDerivAt z).sub_const _
  have sv':ContDiffAt ℝ ∞ v (e a):=ea ▸ sv
  have root:=sv'.differentiableAt (by simp)
  have first:fderiv ℝ u a=(fderiv ℝ v 0).comp (sublinearSepExpDeriv a):=by
    rw [germ.fderiv_eq,←ea]
    exact (root.hasFDerivAt.comp a (de a)).fderiv
  refine ⟨fun b=>by rw [first];rfl,?_⟩
  intro b c
  let M:ℂ→L[ℝ]ℂ:=(ContinuousLinearMap.mul ℝ ℂ) c
  let j:ℂ→ℂ:=fun z=>M (Complex.exp z)
  let V:=fun z=>fderiv ℝ v (e z)
  have dv:=((sv'.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.comp a (de a)
  have dj:HasFDerivAt j (M.comp (sublinearSepExpDeriv a)) a:=M.hasFDerivAt.comp a (sublinear_sep_exp_hasFDerivAt a)
  have news:∀ᶠ z in 𝓝 a,DifferentiableAt ℝ v (e z):=by
    exact (de a).continuousAt.tendsto.eventually ((sv'.of_le (by simp : (1:WithTop ℕ∞)≤∞)).eventually (by simp) |>.mono (fun _ h=>h.differentiableAt one_ne_zero))
  have eq:(fun z=>fderiv ℝ u z c)=ᶠ[𝓝 a] (fun z=>V z (j z)):=by
    filter_upwards [germ.fderiv (𝕜:=ℝ),news] with z ge diff
    rw [ge]
    change fderiv ℝ (v ∘ e) z c=_
    rw [(diff.hasFDerivAt.comp z (de z)).fderiv]
    rfl
  rw [eq.fderiv_eq]
  change fderiv ℝ (fun z=>((fderiv ℝ v ∘ e) z) (j z)) a b=_
  rw [(dv.clm_apply dj).fderiv]
  change fderiv ℝ v (e a) (c*(b*Complex.exp a))+fderiv ℝ (fderiv ℝ v) (e a) (b*Complex.exp a) (c*Complex.exp a)=_
  rw [ea,add_comm]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_height_germ_in_exponential_projection_coordinates_has_the_exact_first_and_mixed_second_logarithmic_derivatives_of_its_cartesian_branch
