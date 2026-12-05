import TwoAxisHelicoid.PaperTheOrientedNormalSignOnTheUpperZeroHeightTailPropagatesToEveryLowMaterialSeedOfPositiveConjugateHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
/-- A genuine height inverse on the positive imaginary ray gives one
normal sign on all distant positive-side samples of real physical height
zero. Only end germs and arbitrarily far projected samples enter. -/
theorem every_true_positive_pure_imaginary_exterior_height_ray_selects_one_oriented_normal_sign
    {X:Type*}(P:X→ℂ)(h n:X→ℝ)(H: X→ℂ)(G:ℂ→X)
    (recover:∀T:ℝ,∃A:ℝ,∀q:X,A≤‖P q‖→T≤‖H q‖ ∧ G (H q)=q ∧ (H q).re=h q)
    (ray:∀ᶠ t:ℝ in atTop,ContinuousAt (fun u:ℝ=>n (G ((u:ℂ)*I))) t ∧ n (G ((t:ℂ)*I))≠0):
    ∃(direct:Bool)(D:ℝ),∀q:X,D≤‖P q‖→h q=0→0<(H q).im→if direct then n q<0 else 0<n q:=by
  obtain ⟨b,tail⟩:=eventually_atTop.1 ray
  let f:=fun t:ℝ=>n (G ((t:ℂ)*I))
  have fcont:ContinuousOn f (Ici b):=fun t ht=>(tail t ht).1.continuousWithinAt
  have nz:∀t∈Ici b,f t≠0:=fun t ht=>(tail t ht).2
  obtain ⟨A,limit⟩:=recover b
  have hit(q:X)(aq:A≤‖P q‖)(zero:h q=0)(side:0<(H q).im):
      b≤(H q).im ∧ f (H q).im=n q:=by
    obtain ⟨large,back,re⟩:=limit q aq
    have e:(H q)=(((H q).im:ℂ)*I):=by apply Complex.ext <;> simp [re,zero]
    have normEq:‖H q‖=(H q).im:=by calc
      ‖H q‖=‖(((H q).im:ℂ)*I)‖:=congrArg norm e
      _=(H q).im:=by rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg side.le]
    exact ⟨normEq ▸ large,by change n (G (((H q).im:ℂ)*I))=n q;rw [←e,back]⟩
  rcases lt_or_gt_of_ne (nz b (Set.mem_Ici.mpr le_rfl)) with neg|pos
  · refine ⟨true,A,?_⟩
    intro q aq zero side
    obtain ⟨ge,eq⟩:=hit q aq zero side
    have signs:=every_nonzero_continuous_material_test_on_a_connected_window_preserves_positivity (f:=fun t=>-f t) isPreconnected_Ici fcont.neg
      (fun t ht=>neg_ne_zero.mpr (nz t ht)) (Set.mem_Ici.mpr (le_refl b)) (Set.mem_Ici.mpr ge)
    exact eq ▸ neg_pos.mp (signs.mp (neg_pos.mpr neg))
  · refine ⟨false,A,?_⟩
    intro q aq zero side
    obtain ⟨ge,eq⟩:=hit q aq zero side
    exact eq ▸ (every_nonzero_continuous_material_test_on_a_connected_window_preserves_positivity isPreconnected_Ici fcont nz (Set.mem_Ici.mpr (le_refl b)) (Set.mem_Ici.mpr ge)).mp pos
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_positive_pure_imaginary_exterior_height_ray_selects_one_oriented_normal_sign
