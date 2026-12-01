import TwoAxisHelicoid.DiskMobiusDistance
import TwoAxisHelicoid.EntirePlaneAutomorphism
import TwoAxisHelicoid.AntiholomorphicChartGerms

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Metric
open scoped Topology ComplexConjugate

/-- An antiholomorphic involution of the complex plane has a fixed point.
The affine classification is applied to its composition with conjugation. -/
theorem antiholomorphic_plane_involution_fixed_point (e : ℂ ≃ₜ ℂ)
    (inv : Involutive e)
    (anti : ∀ z : ℂ, AnalyticAt ℂ (e ∘ conj) z) :
    ∃ z : ℂ, e z=z := by
  let c : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  let h := c.trans e
  have hd : Differentiable ℂ h := fun z => (anti z).differentiableAt
  have eid (z : ℂ) : e.symm z=e z := by
    apply e.injective
    rw [e.apply_symm_apply,inv]
  have hi : Differentiable ℂ h.symm := by
    intro z
    have a := reflected_analytic_germ (anti (conj z))
    change DifferentiableAt ℂ (fun w => conj (e.symm w)) z
    simp_rw [eid]
    simpa only [Function.comp_def,starRingEnd_self_apply] using a.differentiableAt
  obtain ⟨k,_,aff⟩ := entire_plane_automorphism_affine h hd hi
  have form (z : ℂ) : e z=k*conj z+e 0 := by
    simpa [h,c] using aff (conj z)
  have zero : k*conj (e 0)+e 0=0 := (form (e 0)).symm.trans (inv 0)
  refine ⟨e 0/2,?_⟩
  rw [form]
  simp only [map_div₀,map_ofNat]
  linear_combination zero/2

/-- Every antiholomorphic involution of the open unit disk has a fixed
point. The proof constructs the hyperbolic midpoint of zero and its
image, using the equality case of Schwarz's lemma. -/
theorem antiholomorphic_disk_involution_fixed_point (f : ℂ → ℂ)
    (maps : MapsTo f complexUnitDisk complexUnitDisk)
    (inv : ∀ z∈complexUnitDisk, f (f z)=z)
    (anti : AnalyticOnNhd ℂ (f ∘ conj) complexUnitDisk) :
    ∃ z∈complexUnitDisk, f z=z := by
  have zeroMem : (0:ℂ)∈complexUnitDisk := by simp
  let a := f 0
  have ha : a∈complexUnitDisk := maps zeroMem
  by_cases az : a=0
  · exact ⟨0,zeroMem,az⟩
  have fa : f a=0 := inv 0 zeroMem
  have ca : conj a∈complexUnitDisk := by simpa using ha
  have can : conj a≠0 := by simpa using az
  let h := diskMobius a ∘ f ∘ conj
  have ah : AnalyticOnNhd ℂ h complexUnitDisk := by
    intro z hz
    have cz : conj z∈complexUnitDisk := by simpa using hz
    change AnalyticAt ℂ (diskMobius a ∘ (f ∘ conj)) z
    exact (diskMobius_analyticAt ha (maps cz)).comp (f := f ∘ conj) (anti z hz)
  have mh : MapsTo h complexUnitDisk complexUnitDisk := by
    intro z hz
    exact diskMobius_mapsTo ha (maps (by simpa using hz))
  have hzero : h 0=0 := by simp [h,diskMobius,a]
  have hca : h (conj a)=-a := by simp [h,fa,diskMobius]
  have slope : ‖dslope h 0 (conj a)‖=(1:ℝ)/1 := by
    rw [dslope_of_ne _ can,slope_def_field,hzero,hca,sub_zero,sub_zero,
      norm_div,norm_neg,norm_conj,div_self (norm_ne_zero_iff.mpr az)]
    norm_num
  obtain ⟨k,_,form⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    ah.differentiableOn (fun z hz => by
      rw [hzero]
      exact ball_subset_closedBall (mh hz)) ⟨conj a,ca,slope⟩
  have kca : conj a*k=-a := by simpa [hzero] using (form ca).symm.trans hca
  let r : ℝ := Real.sqrt (1-‖a‖^2)
  have an : ‖a‖<1 := by simpa using ha
  have rn : 0<1-‖a‖^2 := by nlinarith [norm_nonneg a]
  have rp : 0<r := Real.sqrt_pos.2 rn
  have rs : r^2=1-‖a‖^2 := Real.sq_sqrt rn.le
  let t : ℝ := (1+r)⁻¹
  have tp : 0<t := inv_pos.2 (by positivity)
  have tl : t<1 := inv_lt_one_of_one_lt₀ (by linarith)
  have poly : t^2*‖a‖^2-2*t+1=0 := by
    dsimp [t]
    field_simp
    nlinarith [rs]
  have polyc : (t:ℂ)^2*(‖a‖:ℂ)^2-2*(t:ℂ)+1=0 := by exact_mod_cast poly
  let z : ℂ := (t:ℂ)*a
  have zn : z∈complexUnitDisk := by
    have eq : ‖z‖=t*‖a‖ := by simp [z,abs_of_pos tp]
    have hmul : t*‖a‖≤t := mul_le_of_le_one_right tp.le an.le
    simpa only [complexUnitDisk,mem_ball,dist_zero_right,eq] using hmul.trans_lt tl
  have cz : conj z∈complexUnitDisk := by simpa using zn
  have hz : h (conj z)=-z := by
    rw [form cz]
    simp only [hzero,sub_zero,zero_add,smul_eq_mul,z,map_mul,conj_ofReal]
    rw [mul_assoc,kca]
    ring
  have mob : diskMobius a z=-z := by
    apply (div_eq_iff (diskMobius_den_ne ha zn)).2
    have caa : conj a*a=(‖a‖:ℂ)^2 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ofReal_pow]
    dsimp [z]
    calc
      (t:ℂ)*a-a = (-(t:ℂ)*a)*(1-conj a*((t:ℂ)*a)) := by
        have caa' : conj a*((t:ℂ)*a)=(t:ℂ)*(‖a‖:ℂ)^2 := by rw [← mul_assoc,mul_comm (conj a),mul_assoc,caa]
        rw [caa']
        linear_combination -a*polyc
      _ = -((t:ℂ)*a)*(1-conj a*((t:ℂ)*a)) := by ring
  have equal : diskMobius a (f z)=diskMobius a z := by
    simpa only [h,Function.comp_apply,starRingEnd_self_apply,mob] using hz
  have equality := congrArg (diskMobius (-a)) equal
  rw [diskMobius_inverse ha (maps zn),diskMobius_inverse ha zn] at equality
  exact ⟨z,zn,equality⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.antiholomorphic_plane_involution_fixed_point
#print axioms TwoAxisHelicoid.antiholomorphic_disk_involution_fixed_point
