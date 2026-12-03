import TwoAxisHelicoid.AntiholomorphicInvolutionFixedPoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric
open scoped Topology ComplexConjugate

private theorem disk_holomorphic_involution_rotation {h : ℂ → ℂ}
    (maps : MapsTo h complexUnitDisk complexUnitDisk)
    (hol : AnalyticOnNhd ℂ h complexUnitDisk) (atZero : h 0 = 0)
    {z : ℂ} (hz : z ∈ complexUnitDisk) (nz : z ≠ 0) (eq : ‖h z‖ = ‖z‖) :
    ∃ k : ℂ, ∀ w ∈ complexUnitDisk, h w = w * k := by
  have slope : ‖dslope h 0 z‖ = (1:ℝ)/1 := by
    rw [dslope_of_ne _ nz,slope_def_field,atZero,sub_zero,sub_zero,
      norm_div,eq,div_self (norm_ne_zero_iff.mpr nz)]
    norm_num
  obtain ⟨k,_,form⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    hol.differentiableOn (fun w hw => by
      rw [atZero]
      exact ball_subset_closedBall (maps hw)) ⟨z,hz,slope⟩
  exact ⟨k, fun w hw => by simpa only [atZero,sub_zero,zero_add,smul_eq_mul] using form hw⟩

/-- Every nonidentity holomorphic involution of the unit disk fixes exactly one point there. -/
theorem third_axis_disk_unique_fixed_point (f : ℂ → ℂ)
    (maps : MapsTo f complexUnitDisk complexUnitDisk)
    (inv : ∀ z ∈ complexUnitDisk, f (f z) = z)
    (hol : AnalyticOnNhd ℂ f complexUnitDisk) (nontrivial : ∃ z ∈ complexUnitDisk, f z ≠ z) :
    ∃! z : ℂ, z ∈ complexUnitDisk ∧ f z = z := by
  have zeroMem : (0:ℂ) ∈ complexUnitDisk := by simp
  let a := f 0
  have ha : a ∈ complexUnitDisk := maps zeroMem
  by_cases az : a = 0
  · refine ⟨0, ⟨zeroMem,az⟩, ?_⟩
    rintro w ⟨hw,fix⟩
    by_contra nz
    obtain ⟨k,form⟩ := disk_holomorphic_involution_rotation maps hol az hw nz (congrArg norm fix)
    have wk := (form w hw).symm.trans fix
    have k1 : k = 1 := (mul_left_cancel₀ nz (wk.trans (mul_one w).symm))
    obtain ⟨v,hv,ne⟩ := nontrivial
    exact ne (by simpa [k1] using form v hv)
  have fa : f a = 0 := inv 0 zeroMem
  let h := diskMobius a ∘ f
  have hm : MapsTo h complexUnitDisk complexUnitDisk := (diskMobius_mapsTo ha).comp maps
  have hh : AnalyticOnNhd ℂ h complexUnitDisk := fun z hz =>
    (diskMobius_analyticAt ha (maps hz)).comp (hol z hz)
  have h0 : h 0 = 0 := by simp [h,diskMobius,a]
  have hva : h a = -a := by simp [h,fa,diskMobius]
  obtain ⟨k,form⟩ := disk_holomorphic_involution_rotation hm hh h0 ha az (by rw [hva,norm_neg])
  have km : k = -1 := mul_left_cancel₀ az ((form a ha).symm.trans (by simpa using hva))
  have refl (z : ℂ) (hz : z ∈ complexUnitDisk) : diskMobius a (f z) = -z := by
    simpa only [h,Function.comp_apply,km,mul_neg,mul_one] using form z hz
  have fixed_poly (w : ℂ) (hw : w ∈ complexUnitDisk) (fix : f w = w) :
      conj a * w^2 - 2*w + a = 0 := by
    have hm' := (div_eq_iff (diskMobius_den_ne ha hw)).mp (show diskMobius a w = -w from by simpa only [fix] using refl w hw)
    linear_combination -hm'
  let r : ℝ := Real.sqrt (1-‖a‖^2)
  have an : ‖a‖ < 1 := by simpa using ha
  have rn : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  have rp : 0 < r := Real.sqrt_pos.2 rn
  have rs : r^2 = 1-‖a‖^2 := Real.sq_sqrt rn.le
  let t : ℝ := (1+r)⁻¹
  have tp : 0 < t := inv_pos.2 (by positivity)
  have tl : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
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
  have zfix := congrArg (diskMobius (-a)) ((refl z zn).trans mob.symm)
  rw [diskMobius_inverse ha (maps zn),diskMobius_inverse ha zn] at zfix
  refine ⟨z, ⟨zn,zfix⟩, ?_⟩
  rintro w ⟨hw,wfix⟩
  by_contra ne
  have prod : (w-z)*(conj a*(w+z)-2) = 0 := by
    linear_combination fixed_poly w hw wfix - fixed_poly z zn zfix
  have eq : conj a*(w+z)=2 := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne))
  have wlt : ‖w‖ < 1 := by simpa using hw
  have zlt : ‖z‖ < 1 := by simpa using zn
  have bd : ‖w+z‖ < 2 := lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hbad := congrArg norm eq
  rw [norm_mul,norm_conj] at hbad
  have norm2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [norm2] at hbad
  linarith [mul_le_of_le_one_left (norm_nonneg (w+z)) an.le]

theorem third_axis_plane_unique_fixed_point (e : ℂ ≃ₜ ℂ) (inv : Involutive e)
    (hol : Differentiable ℂ e) (nontrivial : ∃ z, e z ≠ z) :
    ∃! z : ℂ, e z = z := by
  have eqi : (e.symm : ℂ → ℂ) = e := funext fun z => e.injective ((e.apply_symm_apply z).trans (inv z).symm)
  obtain ⟨k,_,form⟩ := entire_plane_automorphism_affine e hol (by rwa [eqi])
  have k1 : k ≠ 1 := by
    intro eq
    have eq0 := (form (e 0)).symm.trans (inv 0)
    rw [eq,one_mul] at eq0
    have b : e 0 = 0 := by linear_combination eq0 / 2
    obtain ⟨z,nz⟩ := nontrivial
    exact nz (by simpa [eq,b] using form z)
  let z := e 0/(1-k)
  have nz : 1-k ≠ 0 := sub_ne_zero.mpr k1.symm
  have zfix : e z=z := by
    rw [form]
    dsimp [z]
    field_simp
    ring
  refine ⟨z,zfix,?_⟩
  intro w hw
  have eq : (k-1)*(w-z) = 0 := by
    linear_combination ((form w).symm.trans hw) - ((form z).symm.trans zfix)
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr k1))

end TwoAxisHelicoid.Paper
