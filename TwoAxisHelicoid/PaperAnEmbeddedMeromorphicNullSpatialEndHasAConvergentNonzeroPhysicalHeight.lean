import TwoAxisHelicoid.PaperEmbeddedSpatialEndsExcludeAMultipleMeromorphicHorizontalPoleAndAnyOppositePoleTwoOrdersLower
import TwoAxisHelicoid.PaperTheFirstTwoCoefficientsOfAMeromorphicNullEndHaveOrthogonalBilinearPairing
import TwoAxisHelicoid.PaperTheLeadingNullVectorDeterminesAnInjectiveRealFrameAndAComplexPlanarProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix Function
open scoped Topology Matrix ComplexConjugate

/-- The complex null immersion has a finite nonzero directional height limit
whenever its spatial primitives are meromorphic in an embedded punctured
end chart. A multiple planar leading pole is excluded by embeddedness. -/
theorem a_meromorphic_null_spatial_primitive_on_an_embedded_end_has_a_finite_normal_height_limit
    (P : Fin 3 → ℂ → ℂ) (Y : ℂ → Fin 3 → ℝ) {s : Set ℂ}
    (hs : s∈𝓝[≠] (0:ℂ)) (inj : InjOn Y s) (smooth : ContinuousOn Y s)
    (mp : ∀ j, MeromorphicAt (P j) 0)
    (reg : ∀ j, ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ (P j) z)
    (measured : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ j, Y z j=(P j z).re)
    (null : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (fun j => deriv (P j) z)) :
    ∃ w : Fin 3 → ℝ, w≠0 ∧ ∃ l : ℝ, Tendsto (fun z => w ⬝ᵥ Y z) (𝓝[≠] (0:ℂ)) (𝓝 l) := by
  let V := fun z j => P j z
  have mv : MeromorphicAt V 0 := by
    choose e ce using mp
    let N := Finset.univ.sup e
    refine ⟨N,analyticAt_pi_iff.mpr fun j => ?_⟩
    have le := Finset.le_sup (f:=e) (Finset.mem_univ j)
    have a := ((analyticAt_id.sub (analyticAt_const (v:=(0:ℂ)))).pow (N-e j)).mul (ce j)
    convert a using 1
    funext z
    change (z-0)^N*P j z = (z-0)^(N-e j)*((z-0)^(e j)*P j z)
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel le]
  by_cases pos : 0≤ meromorphicOrderAt V 0
  · obtain ⟨g,ag,eq⟩ := mv.meromorphicOrderAt_nonneg_iff.mp pos
    let w : Fin 3 → ℝ := ![1,0,0]
    refine ⟨w,by intro h; have := congrFun h 0; norm_num [w] at this,(g 0 0).re,?_⟩
    have lim := (Complex.continuous_re.comp (continuous_apply (0:Fin 3))).continuousAt.tendsto.comp
      (ag.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ)≤𝓝 0))
    apply lim.congr'
    filter_upwards [eq,measured] with z ez mz
    have co := congrFun ez 0
    change (g z 0).re=w ⬝ᵥ Y z
    have ww : w ⬝ᵥ Y z=Y z 0 := by simp [w];rfl
    rw [ww,mz 0]
    exact congrArg Complex.re co.symm
  have neg := lt_of_not_ge pos
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp neg.ne_top
  have dn : d<0 := WithTop.coe_lt_coe.mp (by rw [hd,WithTop.coe_zero]; exact neg)
  let m := d.natAbs
  have md : (m:ℤ)= -d := by rw [show m=d.natAbs from rfl,Int.natCast_natAbs,abs_of_neg dn]
  have hm : 0 < m := Int.natAbs_pos.mpr dn.ne
  obtain ⟨F,aF,nF,rep⟩ := (meromorphicOrderAt_eq_int_iff mv).mp hd.symm
  let f := fun j z => F z j
  let a := F 0
  have af (j : Fin 3) : AnalyticAt ℂ (f j) 0 := (analyticAt_pi_iff.mp aF) j
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ j, P j z=f j z/z^m := by
    filter_upwards [rep] with z hz j
    have ej := congrFun hz j
    rw [show d= -(m:ℤ) by omega] at ej
    simpa [V,f,sub_zero,_root_.zpow_neg,zpow_natCast,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using ej
  have normalized (j : Fin 3) : (fun z : ℂ => z^m*P j z) =ᶠ[𝓝[≠] (0:ℂ)] f j := by
    filter_upwards [data,self_mem_nhdsWithin] with z hz nz
    rw [hz j,mul_div_cancel₀ _ (pow_ne_zero m (show z≠0 from nz))]
  obtain ⟨nil,nextCoeff⟩ := normalized_meromorphic_null_end_has_null_leading_term_and_orthogonal_next_coefficient P f m hm af reg normalized null
  obtain ⟨w,wn,orth,frame⟩ := a_nonzero_null_leading_vector_has_an_injective_real_normal_frame a nil nF
  let dot := fun (b : Fin 3 → ℂ) (z : ℂ) => b ⬝ᵥ F z
  have ad (b : Fin 3 → ℂ) : AnalyticAt ℂ (dot b) 0 := by
    simpa only [dot,vec3_dotProduct,f] using! (((analyticAt_const.mul (af 0)).add (analyticAt_const.mul (af 1))).add (analyticAt_const.mul (af 2)) : AnalyticAt ℂ (fun z => b 0*f 0 z+b 1*f 1 z+b 2*f 2 z) 0)
  have measuredDot : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ b : Fin 3 → ℂ,
      b ⬝ᵥ V z=dot b z/z^m := by
    filter_upwards [data] with z hz b
    simp only [dot,vec3_dotProduct,V,hz,f]
    ring
  by_cases one : m=1
  · let W := dot (fun j => (w j:ℂ))
    have wz : W 0=0 := orth
    have dc := continuousAt_dslope_same.mpr (ad (fun j => (w j:ℂ))).differentiableAt
    refine ⟨w,wn,(dslope W 0 0).re,?_⟩
    apply (Complex.continuous_re.continuousAt.tendsto.comp (dc.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [measured,measuredDot,self_mem_nhdsWithin] with z mz dz nz
    have eq := dz (fun j => (w j:ℂ))
    change _=W z/z^m at eq
    have z0 : z≠0 := nz
    have slope : dslope W 0 z=W z/z := by
      have v := sub_smul_dslope W 0 z
      rw [wz,sub_zero,sub_zero,smul_eq_mul] at v
      exact (eq_div_iff z0).mpr ((mul_comm _ _).trans v)
    rw [one,pow_one] at eq
    change (dslope W 0 z).re=w ⬝ᵥ Y z
    rw [slope,←eq]
    simp only [vec3_dotProduct,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,mz,V]
  · have many : 1 < m := by omega
    let H := fun z : ℂ => (2:ℂ)*((fun j => conj (a j)) ⬝ᵥ (fun j => ((Y z j):ℂ)))
    let u := dot (fun j => conj (a j))
    let v := dot a
    have unit : u 0≠0 := by
      intro eq
      have bad := congrArg Complex.re eq
      change (((fun j => conj (a j)) ⬝ᵥ a):ℂ).re=0 at bad
      simp only [vec3_dotProduct,add_re,mul_re,conj_re,conj_im] at bad
      have p := nullMetric_pos nil nF
      change 0<(a 0).re^2+(a 1).re^2+(a 2).re^2 at p
      nlinarith [sq_nonneg (a 0).im,sq_nonneg (a 1).im,sq_nonneg (a 2).im]
    have zv : v 0=0 := by
      change a ⬝ᵥ a=0
      simpa only [vec3_dotProduct,←sq] using (show (a 0)^2+(a 1)^2+(a 2)^2=0 from nil)
    have dv : HasDerivAt v (a ⬝ᵥ (fun j => deriv (f j) 0)) 0 := by
      simpa only [v,dot,vec3_dotProduct,f] using! ((((af 0).differentiableAt.hasDerivAt.const_mul (a 0)).add
        ((af 1).differentiableAt.hasDerivAt.const_mul (a 1))).add ((af 2).differentiableAt.hasDerivAt.const_mul (a 2)) : HasDerivAt
          (fun z => a 0*f 0 z+a 1*f 1 z+a 2*f 2 z) _ 0)
    have dv0 := dv.deriv.trans (nextCoeff many)
    have hg : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z=u z/z^m+conj (v z/z^m) := by
      filter_upwards [measuredDot,measured] with z dz mz
      dsimp only [H,u,v]
      rw [←dz,←dz]
      simpa only [mz,V] using null_frame_complex_projection_of_real_parts a (V z)
    have cont : ContinuousOn (fun z => w ⬝ᵥ Y z) s := by
      have ct : Continuous (fun p : Fin 3 → ℝ => w ⬝ᵥ p) := by simp only [vec3_dotProduct];fun_prop
      exact ct.comp_continuousOn smooth
    have bad := no_embedded_multiple_pole_with_antiholomorphic_part_two_orders_lower (m-2) (ad _) unit (ad _) zv dv0
      (by simpa only [Nat.sub_add_cancel many] using hg) hs cont
    exact (bad (fun _ hx _ hy eq => inj hx hy (frame eq))).elim

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_meromorphic_null_spatial_primitive_on_an_embedded_end_has_a_finite_normal_height_limit
