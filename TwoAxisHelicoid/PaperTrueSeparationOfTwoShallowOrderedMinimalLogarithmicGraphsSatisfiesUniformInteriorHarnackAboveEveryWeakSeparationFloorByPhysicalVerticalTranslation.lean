import TwoAxisHelicoid.PaperTheActualSignedAngularDerivativeOfEveryShallowPhysicalMinimalLogarithmicGraphSatisfiesTheScaleInvariantInteriorHarnackBoundAboveEveryLocalFloor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_actual_separation_of_any_two_true_shallow_minimal_logarithmic_sheets_obeys_the_uniform_harnack_inequality_above_any_signed_weak_floor
    (f g:ℂ→ℝ)(a:ℂ){r:ℝ}(rp:0<r)(b:ℝ)
    (fld:∀z∈ball a (2*r),ContDiffAt ℝ 2 f z ∧ SublinearSepLogMinimal f z ∧ sublinearSepGradSq f z≤Real.exp (2*z.re)/4)
    (gl:∀z∈ball a (2*r),ContDiffAt ℝ 2 g z ∧ SublinearSepLogMinimal g z ∧ sublinearSepGradSq g z≤Real.exp (2*z.re)/4)
    (floor:∀z∈ball a (2*r),b≤g z-f z)
    {x w:ℂ}(hx:x∈ball a (r/2))(hw:w∈ball a (r/2)):
    (g x-f x)-b ≤ minimalGraphSeparationHarnackConstant*((g w-f w)-b):=by
  let D(z:ℂ):=g z-f z
  have every(b':ℝ)(bb:b'<b):D x-b'≤ minimalGraphSeparationHarnackConstant*(D w-b'):=by
    let F(z:ℂ):=f z+b'
    have ff(z:ℂ)(hz:z∈ball a (2*r)):ContDiffAt ℝ 2 F z ∧ SublinearSepLogMinimal F z ∧ sublinearSepGradSq F z≤Real.exp (2*z.re)/4:=by
      have orig:=fld z hz
      have same:=adding_a_real_constant_preserves_both_components_of_the_logarithmic_minimal_graph_flux f b'
      refine ⟨orig.1.add contDiffAt_const,?_,?_⟩
      · change SublinearSepLogMinimal (fun z=>f z+b') z
        unfold SublinearSepLogMinimal at *
        rw [same.1,same.2]
        exact orig.2.1
      · simpa only [F,sublinearSepGradSq,fderiv_add_const] using orig.2.2
    have sub:ball a r⊆ball a (2*r):=ball_subset_ball (by linarith)
    have ord(z:ℂ)(hz:z∈ball a r):F z<g z:=by dsimp only [F];linarith only [bb,floor z (sub hz)]
    have bound:=sector_harnack_log_ball (u₁:=F) (u₂:=g) isOpen_ball (fun z hz=>(ff z hz).1) (fun z hz=>(gl z hz).1) (fun z hz=>(ff z hz).2.1) (fun z hz=>(gl z hz).2.1) (fun z hz=>(ff z hz).2.2) (fun z hz=>(gl z hz).2.2) rp (closedBall_subset_ball (by linarith)) ord hx hw
    change g x-(f x+b')≤ minimalGraphSeparationHarnackConstant*(g w-(f w+b')) at bound
    simpa only [D,sub_add_eq_sub_sub] using bound
  have left:Tendsto (fun t:ℝ=>D x-t) (𝓝[<] b) (𝓝 (D x-b)):=(continuous_const.sub continuous_id).continuousWithinAt.tendsto
  have right:Tendsto (fun t:ℝ=>minimalGraphSeparationHarnackConstant*(D w-t)) (𝓝[<] b) (𝓝 (minimalGraphSeparationHarnackConstant*(D w-b))):=(continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt.tendsto
  have near:∀ᶠ t in 𝓝[<] b,t<b:=self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto left right (near.mono fun t ht=>every t ht)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_separation_of_any_two_true_shallow_minimal_logarithmic_sheets_obeys_the_uniform_harnack_inequality_above_any_signed_weak_floor
