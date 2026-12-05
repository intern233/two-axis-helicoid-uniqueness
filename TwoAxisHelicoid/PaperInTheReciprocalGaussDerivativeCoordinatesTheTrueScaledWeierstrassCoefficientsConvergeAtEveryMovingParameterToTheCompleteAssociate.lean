import TwoAxisHelicoid.PaperEveryPolarLogarithmicGaussGermConvergesToTheFullExponentialOnItsReciprocalDerivativeScaleEvenAtMovingParameters
import TwoAxisHelicoid.PaperTheCompleteExponentialGaussAssociateWithAnyNonzeroPhaseHasAnEntireRegularHarmonicPrimitiveAndCannotLieInAnyAffinePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology

theorem in_reciprocal_gauss_derivative_coordinates_the_full_scaled_measured_weierstrass_coefficients_converge_at_every_moving_parameter_to_the_complete_exponential_associate
    {g G h P:ℂ→ℂ}{n d k:ℤ}(mg:MeromorphicAt G 0)(mh:MeromorphicAt h 0)(dg:d< -1)(hk:k<0)
    (og:meromorphicOrderAt G 0=(d:WithTop ℤ))(oh:meromorphicOrderAt h 0=(k:WithTop ℤ))
    (data:∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt P (G z-(n:ℂ)/z) z ∧ g z=z^n*exp (P z))
    {ι:Type*}{l:Filter ι}{p w a:ι→ℂ}{v c b:ℂ}(p0:Tendsto p l (𝓝[≠](0:ℂ)))(wt:Tendsto w l (𝓝 v))
    (gc:Tendsto (fun i=>g (p i)) l (𝓝 (exp c)))(phase:Tendsto (fun i=>a i*h (p i)/G (p i)) l (𝓝 b)):
    let q:=fun i=>p i+w i/G (p i)
    Tendsto q l (𝓝[≠](0:ℂ)) ∧ Tendsto (fun i=>g (q i)) l (𝓝 (exp (v+c))) ∧
    ∀j:Fin 3,Tendsto (fun i=>a i/G (p i)*weierstrassTriple (g (q i)) (h (q i)) j) l (𝓝 (weierstrassTriple (exp (v+c)) b j)):=by
  intro q
  obtain ⟨q0,_,_,hr,_⟩:=a_polar_logarithmic_derivative_of_order_at_least_two_gives_an_entire_rescaling_parameter_on_which_every_other_meromorphic_pole_has_constant_relative_value mg mh dg hk og oh p0 wt
  obtain ⟨_,gr⟩:=at_every_center_approaching_a_polar_logarithmic_gauss_germ_the_material_gauss_map_divided_by_its_central_value_converges_to_the_full_exponential_on_its_reciprocal_derivative_scale mg dg og data p0 wt
  have gt:Tendsto (fun i=>g (q i)) l (𝓝 (exp (v+c))):=by
    rw [exp_add]
    apply (gr.mul gc).congr'
    filter_upwards [gc.eventually_ne (exp_ne_zero c)] with i nz
    exact div_mul_cancel₀ _ nz
  refine ⟨q0,gt,?_⟩
  have never:=p0.eventually ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero mh).mp (by rw [oh];exact WithTop.coe_ne_top))
  have scaled:Tendsto (fun i=>a i/G (p i)*h (q i)) l (𝓝 b):=by
    apply (show Tendsto (fun i=>a i*h (p i)/G (p i)*(h (q i)/h (p i))) l (𝓝 b) by simpa only [mul_one] using phase.mul hr).congr'
    filter_upwards [never] with i hn
    field_simp
  intro j
  have hom(t u:ℂ):weierstrassTriple t u j=weierstrassTriple t 1 j*u:=by fin_cases j <;> simp [weierstrassTriple]
  have cont:ContinuousAt (fun t:ℂ=>weierstrassTriple t 1 j) (exp (v+c)):=by
    fin_cases j <;> dsimp [weierstrassTriple] <;> fun_prop (disch:=exact exp_ne_zero _)
  rw [hom]
  apply ((cont.tendsto.comp gt).mul scaled).congr
  intro i
  change weierstrassTriple (g (q i)) 1 j*(a i/G (p i)*h (q i))=a i/G (p i)*weierstrassTriple (g (q i)) (h (q i)) j
  rw [hom (g (q i)) (h (q i))];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_reciprocal_gauss_derivative_coordinates_the_full_scaled_measured_weierstrass_coefficients_converge_at_every_moving_parameter_to_the_complete_exponential_associate
