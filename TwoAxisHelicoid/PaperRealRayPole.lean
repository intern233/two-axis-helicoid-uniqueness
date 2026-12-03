import TwoAxisHelicoid.PaperHalfplanePole

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

private theorem distinct_small_equal_real_power {n : ℕ} (hn : 1<n) {δ : ℝ} (hδ : 0<δ) (B : ℝ) :
    ∃ z w : ℂ, z≠w ∧ 0<‖z‖ ∧ ‖z‖<δ ∧ 0<‖w‖ ∧ ‖w‖<δ ∧ z^n=w^n ∧ B<((z^n)⁻¹).re ∧ ((z^n)⁻¹).im=0 := by
  let ζ := exp (2*(Real.pi:ℂ)*I/n)
  have primitive : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have zn := primitive.pow_eq_one
  have norm : ‖ζ‖=1 := Complex.norm_eq_one_of_pow_eq_one zn (by omega)
  have notOne : ζ≠1 := by
    intro h
    have div := primitive.dvd_of_pow_eq_one 1 (by simp [h])
    exact hn.not_ge (Nat.le_of_dvd (by decide) div)
  obtain ⟨r,hr,rmin⟩ := exists_between (lt_min (lt_min hδ zero_lt_one) (inv_pos.mpr (show 0 < |B|+1 by positivity)))
  have rd := rmin.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have r1 : r<1 := rmin.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have rlim : r<(|B|+1)⁻¹ := rmin.trans_le (min_le_right _ _)
  have power : r^n≤r := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le r1.le) hr.le).trans_eq (one_mul _)
  have big : B<(r^n)⁻¹ := lt_of_lt_of_le ((le_abs_self B).trans_lt (by linarith : |B| < |B|+1))
    (((lt_inv_comm₀ (by positivity : 0 < |B|+1) hr).mpr rlim).le.trans ((inv_le_inv₀ hr (pow_pos hr _)).mpr power))
  refine ⟨(r:ℂ),(r:ℂ)*ζ,?_,?_,?_,?_,?_,?_,?_⟩
  · intro eq
    exact notOne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (eq.symm.trans (mul_one _).symm))
  · simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hr
  · simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using rd
  · simpa only [norm_mul,norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hr
  · simpa only [norm_mul,norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using rd
  · rw [mul_pow,zn,mul_one]
  · exact ⟨by simpa only [← Complex.ofReal_pow,← Complex.ofReal_inv,Complex.ofReal_re] using big,
      by simp only [← Complex.ofReal_pow,← Complex.ofReal_inv,Complex.ofReal_im]⟩

theorem simple_pole_of_real_ray_injectivity {H : ℂ → ℂ} (hm : MeromorphicAt H 0)
    (negative : meromorphicOrderAt H 0 < 0) {R B : ℝ} (hR : 0 < R)
    (inj : Set.InjOn H {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R ∧ B < (H z).re ∧ (H z).im=0}) :
    meromorphicOrderAt H 0 = ((-1:ℤ) : WithTop ℤ) := by
  obtain ⟨m, hmo⟩ := WithTop.ne_top_iff_exists.mp negative.ne_top
  have hmneg : m < 0 := WithTop.coe_lt_coe.mp (by rw [hmo, WithTop.coe_zero]; exact negative)
  cases m with
  | ofNat j => exact ((Int.natCast_nonneg j).not_gt hmneg).elim
  | negSucc j =>
    have order : meromorphicOrderAt H 0 = ((-(j.succ:ℤ):ℤ):WithTop ℤ) := hmo.symm
    by_cases hj : j = 0
    · subst j; exact hmo.symm
    exfalso
    have n : 1 < j.succ := by omega
    obtain ⟨f,k,_,ak,f0,k0,right,_,normal⟩ :=
      meromorphic_pole_power_coordinate hm (Nat.succ_pos j) order
    have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
      simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℂ))
    have kp : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨kt,?_⟩
      filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w eq nz
      exact fun zero => nz (eq.symm.trans ((congrArg f zero).trans f0))
    have localData : ∀ᶠ w in 𝓝[≠] (0:ℂ), f (k w) = w ∧ 0 < ‖k w‖ ∧ ‖k w‖ < R ∧
        H (k w) = (w ^ j.succ)⁻¹ := by
      filter_upwards [right.filter_mono nhdsWithin_le_nhds, kp.eventually normal,
        kp.eventually self_mem_nhdsWithin, kt.eventually (ball_mem_nhds (0:ℂ) hR)] with w hi hn hz hs
      exact ⟨hi, norm_pos_iff.mpr hz, mem_ball_zero_iff.mp hs, by rw [hn, hi]⟩
    obtain ⟨d, hd, small⟩ := Metric.mem_nhdsWithin_iff.mp localData
    obtain ⟨z,w,ne,zp,zd,wp,wd,pow,high,realval⟩ := distinct_small_equal_real_power n hd B
    have get (u : ℂ) (hu : 0 < ‖u‖) (hs : ‖u‖ < d) := small (show u ∈ ball (0:ℂ) d ∩ {0}ᶜ
      from ⟨mem_ball_zero_iff.mpr hs, norm_pos_iff.mp hu⟩)
    obtain ⟨hz, hz1, hz2, hvz⟩ := get z zp zd
    obtain ⟨hw, hw1, hw2, hvw⟩ := get w wp wd
    have eq : H (k z) = H (k w) := by rw [hvz, hvw, pow]
    have hi : B < (H (k z)).re := hvz ▸ high
    have same := inj (show k z ∈ _ from ⟨hz1,hz2,hi,hvz ▸ realval⟩) (show k w ∈ _ from ⟨hw1,hw2,eq ▸ hi,eq ▸ (hvz ▸ realval)⟩) eq
    exact ne (hz.symm.trans ((congrArg f same).trans hw))

end TwoAxisHelicoid.Paper
