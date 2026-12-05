import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- At a pole two nonzero arguments with ratio tending to one have
height values with ratio tending to one, for any original filter. -/
theorem relative_perturbations_of_an_actual_pole_preserve_its_complex_value_to_relative_error
    {F:ℂ→ℂ}(mer:MeromorphicAt F 0){n:ℕ}(ord:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    {I:Type*}{l:Filter I}{p q:I→ℂ}(p0:Tendsto p l (𝓝[≠] (0:ℂ)))(near:Tendsto (fun i=>q i/p i) l (𝓝 1)):
    Tendsto q l (𝓝[≠] (0:ℂ)) ∧ Tendsto (fun i=>F (q i)/F (p i)) l (𝓝 1):=by
  obtain ⟨u,au,un,germ⟩:=(meromorphicOrderAt_eq_int_iff mer).mp ord
  have pn:∀ᶠ i in l,p i≠0:=p0 self_mem_nhdsWithin
  have ratio:∀ᶠ i in l,q i/p i≠0:=near.eventually_ne one_ne_zero
  have qn:∀ᶠ i in l,q i≠0:=(pn.and ratio).mono (fun i h e=>h.2 (by rw [e,zero_div]))
  have qlim:Tendsto q l (𝓝 (0:ℂ)):=by
    apply (show Tendsto (fun i=>(q i/p i)*p i) l (𝓝 (0:ℂ)) by simpa only [mul_zero] using near.mul (p0.mono_right nhdsWithin_le_nhds)).congr'
    exact pn.mono (fun i hp=>div_mul_cancel₀ _ hp)
  have q0:Tendsto q l (𝓝[≠](0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨qlim,qn⟩
  have uq:=au.continuousAt.tendsto.comp qlim
  have up:=au.continuousAt.tendsto.comp (p0.mono_right nhdsWithin_le_nhds)
  have vv:Tendsto (fun i=>(q i/p i)^n) l (𝓝 (1:ℂ)):=by simpa only [one_pow] using near.pow n
  have rr:Tendsto (fun i=>((q i/p i)^n)⁻¹*(u (q i)/u (p i))) l (𝓝 1):=by
    simpa only [inv_one,div_self un,one_mul,Pi.div_apply,Function.comp_apply] using (vv.inv₀ one_ne_zero).mul (uq.div up un)
  refine ⟨q0,rr.congr' ?_⟩
  filter_upwards [p0.eventually germ,q0.eventually germ,up.eventually_ne un,pn,qn] with i fp fq uu np nq
  rw [fp,fq,sub_zero,sub_zero,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,smul_eq_mul,smul_eq_mul,div_pow]
  field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.relative_perturbations_of_an_actual_pole_preserve_its_complex_value_to_relative_error
