import TwoAxisHelicoid.PaperInTheReciprocalGaussDerivativeCoordinatesTheTrueScaledWeierstrassCoefficientsConvergeAtEveryMovingParameterToTheCompleteAssociate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology

theorem each_actual_complex_weierstrass_primitive_in_reciprocal_gauss_derivative_coordinates_converges_in_position_to_the_same_complete_associate
    {g G h P:ℂ→ℂ}{n d k:ℤ}(mg:MeromorphicAt G 0)(mh:MeromorphicAt h 0)(dg:d< -1)(hk:k<0)
    (og:meromorphicOrderAt G 0=(d:WithTop ℤ))(oh:meromorphicOrderAt h 0=(k:WithTop ℤ))
    (data:∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt P (G z-(n:ℂ)/z) z ∧ g z=z^n*exp (P z))
    {ι:Type*}{l:Filter ι}{p a:ι→ℂ}{c b:ℂ}(p0:Tendsto p l (𝓝[≠](0:ℂ)))
    (gc:Tendsto (fun i=>g (p i)) l (𝓝 (exp c)))(phase:Tendsto (fun i=>a i*h (p i)/G (p i)) l (𝓝 b)) 
    {F:Fin 3→ℂ→ℂ}(material:∀j:Fin 3,∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt (F j) (weierstrassTriple (g z) (h z) j) z):
    ∀(w:ℂ)(j:Fin 3),Tendsto (fun i=>a i*(F j (p i+w/G (p i))-F j (p i))) l
      (𝓝 (exponentialGaussAssociatePrimitive c b w j-exponentialGaussAssociatePrimitive c b 0 j)):=by
  intro w j
  let q:=fun i (t:ℝ)=>p i+(t:ℂ)*w/G (p i)
  let D:=fun i (t:ℝ)=>w*(a i/G (p i)*weierstrassTriple (g (q i t)) (h (q i t)) j)
  let B:=fun t:ℝ=>w*weierstrassTriple (exp ((t:ℂ)*w+c)) b j
  let H:=fun t:ℝ=>exponentialGaussAssociatePrimitive c b ((t:ℂ)*w) j
  have line(t:ℝ):HasDerivAt (fun x:ℝ=>(x:ℂ)*w) w t:=by simpa only [one_mul] using (show HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t from ofRealCLM.hasDerivAt).mul_const w
  have hd(t:ℝ):HasDerivAt H (B t) t:=by
    have d:=(hasDerivAt_pi.mp (exponential_gauss_associate_complex_derivative c b ((t:ℂ)*w))) j
    exact (d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (line t)
  have join(t:ℝ):let J:=l×ˢ𝓝 t
      Tendsto (fun y:ι×ℝ=>q y.1 y.2) J (𝓝[≠](0:ℂ)) ∧
      Tendsto (fun y:ι×ℝ=>D y.1 y.2) J (𝓝 (B t)):=by
    intro J
    have tp:Tendsto (fun y:ι×ℝ=>(y.2:ℂ)) J (𝓝 (t:ℂ)):=continuous_ofReal.continuousAt.tendsto.comp tendsto_snd
    obtain ⟨q0,_,all⟩:=in_reciprocal_gauss_derivative_coordinates_the_full_scaled_measured_weierstrass_coefficients_converge_at_every_moving_parameter_to_the_complete_exponential_associate mg mh dg hk og oh data (p0.comp tendsto_fst) (tp.mul_const w) (gc.comp tendsto_fst) (phase.comp tendsto_fst)
    refine ⟨q0,?_⟩
    simpa only [D,B,q,Function.comp_apply] using (all j).const_mul w
  have fd(t:ℝ):∀ᶠ y:ι×ℝ in l×ˢ𝓝 t, HasDerivAt (fun x:ℝ=>a y.1*F j (q y.1 x)) (D y.1 y.2) y.2:=by
    filter_upwards [(join t).1.eventually (material j)] with y dy
    let i:=y.1
    have dq:HasDerivAt (q i) (w/G (p i)) y.2:=by
      simpa only [q,mul_div_assoc,one_mul] using (((show HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 y.2 from ofRealCLM.hasDerivAt).mul_const (w/G (p i))).const_add (p i))
    have d:=((dy.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y.2 dq).const_mul (a i)
    apply d.congr_deriv
    change a i*(w/G (p i)*weierstrassTriple (g (q i y.2)) (h (q i y.2)) j)=D i y.2
    dsimp only [D];ring
  have cb:Continuous B:=by
    fin_cases j <;> dsimp [B,weierstrassTriple] <;> fun_prop (disch:=intro x;exact exp_ne_zero _)
  have diff:=joint_convergence_of_the_derivatives_along_a_fixed_unit_interval_controls_the_exact_differences_of_the_material_endpoints (f:=fun i (t:ℝ)=>a i*F j (q i t)) (D:=D) (h:=H) (B:=B) (fun t _=>hd t) (fun t _=>fd t)
    (fun t _=>by simpa only [sub_self,Function.comp_apply] using (join t).2.sub (cb.continuousAt.tendsto.comp tendsto_snd))
  simpa only [q,H,ofReal_one,one_mul,ofReal_zero,zero_mul,zero_div,add_zero,mul_sub] using diff

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_complex_weierstrass_primitive_in_reciprocal_gauss_derivative_coordinates_converges_in_position_to_the_same_complete_associate
