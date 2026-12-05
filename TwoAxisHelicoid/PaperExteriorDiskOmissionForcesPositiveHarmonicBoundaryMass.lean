import TwoAxisHelicoid.PaperUpperHalfPlaneGreenKernelOffAnOmittedDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate
/-- The exponential of the slab coordinate is dense in the entire
upper half-plane when the two physical slab faces have disjoint harmonic
data. Omitting a ball would contribute a positive harmonic Green kernel
dominated simultaneously by the distances to both faces. -/
theorem disjoint_slab_boundaries_force_dense_exponential_height
    {H:ℂ→ℂ}{lo hi:ℝ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (range:∀z∈complexUnitDisk,(H z).re∈Ioo lo hi)
    (disj:∀u:ℂ→ℝ,HarmonicOnNhd u complexUnitDisk →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤(H z).re-lo ∧ u z≤hi-(H z).re) →
      ∀z∈complexUnitDisk,u z=0):
    ∀c:ℂ,0<c.im → c∈closure ((fun z:ℂ=>Complex.exp (((Real.pi/(hi-lo):ℝ):ℂ)*I*(H z-(lo:ℂ)))) '' complexUnitDisk):=by
  intro c hc
  rw [Metric.mem_closure_iff]
  intro δ dpos
  by_contra! missed
  let s:=Real.pi/(hi-lo)
  let W:=fun z:ℂ=>Complex.exp ((s:ℂ)*I*(H z-(lo:ℂ)))
  have omitted(z:ℂ)(hz:z∈complexUnitDisk):δ≤‖W z-c‖:=by
    simpa only [dist_eq_norm,norm_sub_rev c] using missed (W z) ⟨z,hz,rfl⟩
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  have order:=lt_trans (range 0 zero).1 (range 0 zero).2
  have sp:0<s:=div_pos Real.pi_pos (sub_pos.mpr order)
  have span:s*(hi-lo)=Real.pi:=div_mul_cancel₀ _ (sub_ne_zero.mpr order.ne')
  have data(z:ℂ)(hz:z∈complexUnitDisk):
      0<(W z).im ∧ (W z).im/‖W z‖≤ s*((H z).re-lo) ∧ (W z).im/‖W z‖≤ s*(hi-(H z).re):=by
    let b:=s*((H z).re-lo)
    have bp:0<b:=mul_pos sp (sub_pos.mpr (range z hz).1)
    have rem:Real.pi-b=s*(hi-(H z).re):=by dsimp [b];linarith only [span]
    have bπ:b<Real.pi:=sub_pos.mp (rem ▸ mul_pos sp (sub_pos.mpr (range z hz).2))
    have value:(W z).im=Real.exp (-(s*(H z).im))*Real.sin b:=by
      dsimp only [W,b];rw [Complex.exp_im];simp [Complex.mul_re,Complex.mul_im]
    have norm:‖W z‖=Real.exp (-(s*(H z).im)):=by dsimp only [W];rw [Complex.norm_exp];simp [Complex.mul_re,Complex.mul_im]
    rw [value,norm,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    refine ⟨mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi bp bπ),Real.sin_le bp.le,?_⟩
    rw [←rem,←Real.sin_pi_sub b];exact Real.sin_le (sub_nonneg.mpr bπ.le)
  let k:=2*c.im*((δ+‖c‖)/δ^2)
  have kp:0<k:=by dsimp only [k];positivity
  let P:=fun z=>Real.log ‖W z-conj c‖-Real.log ‖W z-c‖
  have ph:HarmonicOnNhd P complexUnitDisk:=by
    intro z hz
    have wa:AnalyticAt ℂ W z:=((analyticAt_const.mul ((an z hz).sub analyticAt_const))).cexp
    have nza:W z-conj c≠0:=by
      intro eq
      have yi:=congrArg Complex.im (sub_eq_zero.mp eq)
      rw [conj_im] at yi
      linarith [(data z hz).1]
    have nzb:W z-c≠0:=norm_pos_iff.mp (dpos.trans_le (omitted z hz))
    exact ((wa.sub analyticAt_const).harmonicAt_log_norm nza).sub ((wa.sub analyticAt_const).harmonicAt_log_norm nzb)
  let q:=(k*s)⁻¹
  have qp:0<q:=inv_pos.mpr (mul_pos kp sp)
  have harm:HarmonicOnNhd (fun z=>q*P z) complexUnitDisk:=fun z hz=>(ph z hz).const_smul (c:=q)
  have div(z:ℂ)(hz:z∈complexUnitDisk):0<q*P z ∧ q*P z≤(H z).re-lo ∧ q*P z≤hi-(H z).re:=by
    have h:=upper_halfplane_log_green_le_sine_off_ball (W z) c (data z hz).1 hc dpos (omitted z hz)
    have pos:0<P z:=h.1
    have kbound:P z≤k*((W z).im/‖W z‖):=h.2
    have el(X:ℝ)(e:(W z).im/‖W z‖≤ s*X):q*P z≤X:=by
      dsimp only [q]
      rw [←div_eq_inv_mul]
      apply (div_le_iff₀ (mul_pos kp sp)).mpr
      calc
        _≤k*((W z).im/‖W z‖):=kbound
        _≤k*(s*X):=mul_le_mul_of_nonneg_left e kp.le
        _=_:=by ring
    exact ⟨mul_pos qp pos,el _ (data z hz).2.1,el _ (data z hz).2.2⟩
  have end0:=disj _ harm (fun z hz=>⟨(div z hz).1.le,(div z hz).2⟩) 0 zero
  exact (div 0 zero).1.ne' end0
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disjoint_slab_boundaries_force_dense_exponential_height
