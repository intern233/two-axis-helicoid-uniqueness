import TwoAxisHelicoid.PaperAtAGenuineMeromorphicPoleAnArbitrarilySmallRelativePunctureMotionHasArbitrarilySmallRelativeHeight
import Mathlib.Analysis.Meromorphic.Order
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology

theorem a_polar_logarithmic_derivative_of_order_at_least_two_gives_an_entire_rescaling_parameter_on_which_every_other_meromorphic_pole_has_constant_relative_value
    {G h:ℂ→ℂ}(mg:MeromorphicAt G 0)(mh:MeromorphicAt h 0){d k:ℤ}(dg:d< -1)(hk:k<0)
    (og:meromorphicOrderAt G 0=(d:WithTop ℤ))(oh:meromorphicOrderAt h 0=(k:WithTop ℤ))
    {ι:Type*}{l:Filter ι}{p w:ι→ℂ}{v:ℂ}(p0:Tendsto p l (𝓝[≠](0:ℂ)))(wt:Tendsto w l (𝓝 v)):
    let q:=fun i=>p i+w i/G (p i)
    Tendsto q l (𝓝[≠](0:ℂ)) ∧ Tendsto (fun i=>q i/p i) l (𝓝 1) ∧
      Tendsto (fun i=>G (q i)/G (p i)) l (𝓝 1) ∧ Tendsto (fun i=>h (q i)/h (p i)) l (𝓝 1) ∧
      Tendsto (fun i=>(q i*G (p i))⁻¹) l (𝓝 0):=by
  intro q
  have mi:MeromorphicAt (id:ℂ→ℂ) 0:=analyticAt_id.meromorphicAt
  have ord:0<meromorphicOrderAt (((id:ℂ→ℂ)*G)⁻¹) 0:=by
    rw [meromorphicOrderAt_inv,meromorphicOrderAt_mul mi mg,meromorphicOrderAt_id,og]
    norm_cast
    omega
  have small:Tendsto (fun i=>(p i*G (p i))⁻¹) l (𝓝 0):=(tendsto_zero_of_meromorphicOrderAt_pos ord).comp p0
  have add:Tendsto (fun i=>q i/p i) l (𝓝 1):=by
    have lim:=tendsto_const_nhds (f:=l) (x:=(1:ℂ)) |>.add (wt.mul small)
    simp only [mul_zero,add_zero] at lim
    apply lim.congr'
    filter_upwards [p0.eventually self_mem_nhdsWithin] with i nz
    dsimp only [q]
    rw [add_div,div_self (show p i≠0 from nz),mul_inv_rev,div_eq_mul_inv,div_eq_mul_inv]
    ring
  have d' : d=(-((-d).toNat:ℤ)):=by omega
  have k' : k=(-((-k).toNat:ℤ)):=by omega
  obtain ⟨q0,gr⟩:=relative_perturbations_of_an_actual_pole_preserve_its_complex_value_to_relative_error mg (og.trans (by rw [←d'])) p0 add
  obtain ⟨_,hr⟩:=relative_perturbations_of_an_actual_pole_preserve_its_complex_value_to_relative_error mh (oh.trans (by rw [←k'])) p0 add
  refine ⟨q0,add,gr,hr,?_⟩
  have lim:=small.div add one_ne_zero
  simp only [zero_div] at lim
  apply lim.congr'
  filter_upwards [p0.eventually self_mem_nhdsWithin] with i nz
  have ne:p i≠0:=nz
  change (p i*G (p i))⁻¹/(q i/p i)=(q i*G (p i))⁻¹
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [show (G (p i))⁻¹*(p i)⁻¹*(p i*(q i)⁻¹)=(G (p i))⁻¹*((p i)⁻¹*p i)*(q i)⁻¹ by ring,inv_mul_cancel₀ ne,mul_one]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_polar_logarithmic_derivative_of_order_at_least_two_gives_an_entire_rescaling_parameter_on_which_every_other_meromorphic_pole_has_constant_relative_value
