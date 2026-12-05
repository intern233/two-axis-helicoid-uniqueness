import TwoAxisHelicoid.PaperMeromorphicityOfActualScalarDifferentialsIsPreservedByAnAntiholomorphicGermOfPhysicalReflection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology ComplexConjugate
theorem a_nonzero_complex_ray_approaches_the_deleted_origin(c:ℂ)(nz:c≠0):Tendsto (fun t:ℝ=>t • c) (𝓝[≠](0:ℝ)) (𝓝[≠](0:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have lim:Tendsto (fun t:ℝ=>t • c) (𝓝 0) (𝓝 ((0:ℝ) • c)):=continuousAt_id.smul continuousAt_const
    simpa only [zero_smul] using lim.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht using smul_ne_zero ht nz
private theorem zeroRayDerivative {u:ℂ→ℝ}{a:ℂ→ℂ}(c:ℂ)(nz:c≠0)
    (du:∀ᶠ z in 𝓝[≠](0:ℂ),HasFDerivAt u (realCoefficientDerivative (a z)) z)
    (van:∀ᶠ t in 𝓝[≠](0:ℝ),u (t • c)=0):
    ∀ᶠ t in 𝓝[≠](0:ℝ),(c*a (t • c)).re=0:=by
  let L:=ContinuousLinearMap.toSpanSingleton ℝ c
  have locs:∀ᶠ t in 𝓝[≠](0:ℝ),(fun v:ℝ=>u (v • c))=ᶠ[𝓝 t] (fun _=>0):=by
    filter_upwards [eventually_eventually_nhdsWithin.mpr van,self_mem_nhdsWithin] with t eq nt
    change ∀ᶠ v in 𝓝 t,u (v • c)=0
    simpa only [isOpen_compl_singleton.nhdsWithin_eq nt] using eq
  filter_upwards [(a_nonzero_complex_ray_approaches_the_deleted_origin c nz).eventually du,locs] with t d loc
  have der:=d.comp t (L.hasFDerivAt (x:=t))
  have zeroD:=der.congr_of_eventuallyEq loc.symm
  have eq:=zeroD.unique (hasFDerivAt_const (0:ℝ) t)
  have ev:=congrArg (fun D:ℝ→L[ℝ]ℝ=>D 1) eq
  simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,
    realCoefficientDerivative_apply,zero_apply] using ev

/-- If the actual real height vanishes along two perpendicular diameters
of a puncture, every finite meromorphic order of its differential is
odd. Along the two rays the leading Laurent coefficient would otherwise
have vanishing real and imaginary parts, respectively. -/
theorem a_true_height_vanishing_on_two_orthogonal_diameters_excludes_every_even_meromorphic_order
    {u:ℂ→ℝ}{a:ℂ→ℂ}(du:∀ᶠ z in 𝓝[≠](0:ℂ),HasFDerivAt u (realCoefficientDerivative (a z)) z)
    (horizontal:∀ᶠ t in 𝓝[≠](0:ℝ),u (t • (1:ℂ))=0)
    (vertical:∀ᶠ t in 𝓝[≠](0:ℝ),u (t • I)=0)
    (ma:MeromorphicAt a 0)(k:ℤ):meromorphicOrderAt a 0≠((2*k:ℤ):WithTop ℤ):=by
  intro order
  obtain ⟨U,au,un,fac⟩:=(meromorphicOrderAt_eq_int_iff ma).mp order
  have ray(c:ℂ)(cn:c≠0)(s:ℝ)(cs:c^2=(s:ℂ))(sn:s≠0)
      (van:∀ᶠ t in 𝓝[≠](0:ℝ),u (t • c)=0):(c*U 0).re=0:=by
    have p:=a_nonzero_complex_ray_approaches_the_deleted_origin c cn
    have zero:=zeroRayDerivative c cn du van
    have lim:Tendsto (fun t:ℝ=>(c*U (t • c)).re) (𝓝[≠](0:ℝ)) (𝓝 (c*U 0).re):=
      (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul (au.continuousAt.tendsto.comp (p.mono_right nhdsWithin_le_nhds))))
    apply tendsto_nhds_unique lim
    apply tendsto_const_nhds.congr'
    filter_upwards [p.eventually fac,zero,self_mem_nhdsWithin] with t eq vanish tn
    have fact:(t • c)^(2*k:ℤ)=(((t^2*s)^k:ℝ):ℂ):=by
      rw [zpow_mul,show (2:ℤ)=(2:ℕ) by decide,zpow_natCast]
      simp only [Complex.real_smul,mul_pow,cs,Complex.ofReal_zpow,Complex.ofReal_mul,Complex.ofReal_pow]
    change a (t • c)=(t • c-0)^(2*k:ℤ) • U (t • c) at eq
    rw [sub_zero,smul_eq_mul,fact] at eq
    rw [eq,mul_left_comm] at vanish
    have re:((t^2*s)^k)*(c*U (t • c)).re=0:=by simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using vanish
    exact ((mul_eq_zero.mp re).resolve_left (zpow_ne_zero _ (mul_ne_zero (pow_ne_zero _ tn) sn))).symm
  have xr:=ray 1 one_ne_zero 1 (by simp) one_ne_zero horizontal
  have zi:=ray I I_ne_zero (-1) (by simp) (by norm_num) vertical
  apply un
  exact Complex.ext (by simpa using xr) (by simpa using zi)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_height_vanishing_on_two_orthogonal_diameters_excludes_every_even_meromorphic_order
#print axioms TwoAxisHelicoid.Paper.a_nonzero_complex_ray_approaches_the_deleted_origin
