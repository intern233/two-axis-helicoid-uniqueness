import TwoAxisHelicoid.PaperTheReciprocalOfAPolarLogarithmicDerivativeGivesAnEntireTangentParameterWhereEveryOtherMeromorphicPoleHasConstantRelativeValue
import TwoAxisHelicoid.PaperJointSegmentDerivativeConvergenceControlsTheExactEndpointDifferencesOfMovingMaterialCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology

theorem at_every_center_approaching_a_polar_logarithmic_gauss_germ_the_material_gauss_map_divided_by_its_central_value_converges_to_the_full_exponential_on_its_reciprocal_derivative_scale
    {g G P:ℂ→ℂ}{n d:ℤ}(mg:MeromorphicAt G 0)(dg:d< -1)(og:meromorphicOrderAt G 0=(d:WithTop ℤ))
    (data:∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt P (G z-(n:ℂ)/z) z ∧ g z=z^n*exp (P z))
    {ι:Type*}{l:Filter ι}{p w:ι→ℂ}{v:ℂ}(p0:Tendsto p l (𝓝[≠](0:ℂ)))(wt:Tendsto w l (𝓝 v)):
    let q:=fun i=>p i+w i/G (p i)
    Tendsto (fun i=>P (q i)-P (p i)) l (𝓝 v) ∧
      Tendsto (fun i=>g (q i)/g (p i)) l (𝓝 (exp v)):=by
  intro q
  let f:=fun i (t:ℝ)=>p i+(t:ℂ)*w i/G (p i)
  let h:=fun t:ℝ=>(t:ℂ)*v
  let D:=fun i (t:ℝ)=>w i*(G (f i t)/G (p i)-(n:ℂ)*(f i t*G (p i))⁻¹)
  have hd(t:ℝ):HasDerivAt h v t:=by simpa only [h,one_mul] using (show HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t from ofRealCLM.hasDerivAt).mul_const v
  have join(t:ℝ):let j:=l×ˢ𝓝 t
      Tendsto (fun y:ι×ℝ=>f y.1 y.2) j (𝓝[≠](0:ℂ)) ∧
      Tendsto (fun y:ι×ℝ=>D y.1 y.2) j (𝓝 v):=by
    intro j
    have wp:Tendsto (fun y:ι×ℝ=>w y.1) j (𝓝 v):=wt.comp tendsto_fst
    have tp:Tendsto (fun y:ι×ℝ=>(y.2:ℂ)) j (𝓝 (t:ℂ)):=continuous_ofReal.continuousAt.tendsto.comp tendsto_snd
    obtain ⟨fq,_,gr,_,nr⟩:=a_polar_logarithmic_derivative_of_order_at_least_two_gives_an_entire_rescaling_parameter_on_which_every_other_meromorphic_pole_has_constant_relative_value mg mg dg (by omega : d<0) og og (p0.comp tendsto_fst) (tp.mul wp)
    refine ⟨fq,?_⟩
    simpa only [D,f,Function.comp_apply,mul_zero,sub_zero,mul_one] using wp.mul (gr.sub (nr.const_mul (n:ℂ)))
  have fd(t:ℝ):∀ᶠ y:ι×ℝ in l×ˢ𝓝 t,HasDerivAt (fun x:ℝ=>P (f y.1 x)) (D y.1 y.2) y.2:=by
    filter_upwards [(join t).1.eventually data] with y eq
    let i:=y.1
    have df:HasDerivAt (f i) (w i/G (p i)) y.2:=by
      simpa only [f,mul_div_assoc,one_mul] using (((show HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 y.2 from ofRealCLM.hasDerivAt).mul_const (w i/G (p i))).const_add (p i))
    have dd:=(eq.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y.2 df
    exact dd.congr_deriv (by
      change w i/G (p i)*(G (f i y.2)-(n:ℂ)/f i y.2)=D i y.2
      dsimp [D];simp only [div_eq_mul_inv,mul_inv_rev];ring)
  have diff:=joint_convergence_of_the_derivatives_along_a_fixed_unit_interval_controls_the_exact_differences_of_the_material_endpoints (f:=fun i t=>P (f i t)) (D:=D) (h:=h) (B:=fun _=>v) (fun t _=>hd t) (fun t _=>fd t)
    (fun t _=>by simpa only [sub_self] using (join t).2.sub_const v)
  have centered:Tendsto (fun i=>P (q i)-P (p i)) l (𝓝 v):=by
    simpa only [q,f,h,ofReal_zero,ofReal_one,one_mul,zero_mul,zero_div,add_zero,sub_zero] using diff
  refine ⟨centered,?_⟩
  obtain ⟨q0,ratio,_,_,_⟩:=a_polar_logarithmic_derivative_of_order_at_least_two_gives_an_entire_rescaling_parameter_on_which_every_other_meromorphic_pole_has_constant_relative_value mg mg dg (by omega : d<0) og og p0 wt
  have powers:Tendsto (fun i=>(q i/p i)^n) l (𝓝 1):=by simpa only [one_zpow] using ratio.zpow₀ n (Or.inl one_ne_zero)
  apply (show Tendsto (fun i=>(q i/p i)^n*exp (P (q i)-P (p i))) l (𝓝 (exp v)) by simpa only [one_mul,Function.comp_apply] using powers.mul (continuous_exp.continuousAt.tendsto.comp centered)).congr'
  filter_upwards [q0.eventually data,p0.eventually data] with i eq eq0
  rw [eq.2,eq0.2,exp_sub,div_zpow]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_center_approaching_a_polar_logarithmic_gauss_germ_the_material_gauss_map_divided_by_its_central_value_converges_to_the_full_exponential_on_its_reciprocal_derivative_scale
