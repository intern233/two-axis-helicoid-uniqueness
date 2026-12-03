import TwoAxisHelicoid.PolynomialHeightMeromorphic
import TwoAxisHelicoid.AlignedEndDoublePoles

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric
open scoped Topology

/-- A holomorphic primitive with meromorphic derivative is meromorphic. The
puncture value is arbitrary. A radial mean-value estimate gives uniform
polynomial growth even before its precise order is known. -/
theorem meromorphic_primitive_of_meromorphic_derivative {H : ℂ → ℂ}
    (hhol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z)
    (mer : MeromorphicAt (deriv H) 0) : MeromorphicAt H 0 := by
  obtain ⟨N,an⟩ := mer
  let A := fun z : ℂ => (z-(0:ℂ))^N • deriv H z
  let D := ‖A 0‖+1
  have dpos : 0≤D := by dsimp only [D]; positivity
  have cap : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖A z‖<D :=
    (an.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖A 0‖))).filter_mono nhdsWithin_le_nhds
  obtain ⟨R,hR,good⟩ := Metric.mem_nhdsWithin_iff.mp (hhol.and cap)
  have data (z : ℂ) (nz : 0<‖z‖) (sm : ‖z‖<R) : DifferentiableAt ℂ H z ∧ ‖deriv H z‖≤D/‖z‖^N := by
    obtain ⟨diff,b⟩ := good (show z∈ball (0:ℂ) R ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr sm,norm_pos_iff.mp nz⟩)
    refine ⟨diff,(le_div_iff₀ (pow_pos nz _)).mpr ?_⟩
    simpa only [A,sub_zero,norm_smul,norm_pow,mul_comm (‖deriv H z‖)] using b.le
  have diff (z : ℂ) (nz : 0<‖z‖) (sm : ‖z‖<R) := (data z nz sm).1
  let ρ := min 1 (R/4)
  have hr : 0<ρ := lt_min zero_lt_one (by positivity)
  have hhalf : ρ<R/2 := (min_le_right 1 (R/4)).trans_lt (by linarith)
  have inside : ρ<R := hhalf.trans (by linarith)
  obtain ⟨B,bd⟩ := (isCompact_sphere (0:ℂ) ρ).exists_bound_of_continuousOn
    (f := H) (fun z hz => by
      have n : ‖z‖=ρ := by simpa only [mem_sphere,dist_zero_right] using hz
      exact (diff z (n ▸ hr) (n ▸ inside)).continuousAt.continuousWithinAt)
  have radial (z : ℂ) (nz : 0<‖z‖) (small : ‖z‖<ρ) :
      ‖z‖^N*‖H z‖≤|B|+D*ρ := by
    let r := ‖z‖
    let u : ℂ := r⁻¹ • z
    have unit : ‖u‖=1 := by
      rw [show u=r⁻¹ • z from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz)]
      exact inv_mul_cancel₀ nz.ne'
    have n (x : ℝ) (hx : 0≤x) : ‖x • u‖=x := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,unit,mul_one]
    let F := fun x : ℝ => H (x • u)
    have drv (x : ℝ) (hx : x∈Icc r ρ) : HasDerivAt F (u*deriv H (x • u)) x := by
      have pos := nz.trans_le hx.1
      have hd := diff (x • u) (by rw [n _ pos.le]; exact pos) (by rw [n _ pos.le]; exact hx.2.trans_lt inside)
      have axis : HasDerivAt (fun t : ℝ => t • u) u x := by simpa only [id_eq,one_smul] using! (hasDerivAt_id x).smul_const u
      exact (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x axis
    have grad (x : ℝ) (hx : x∈Icc r ρ) : ‖u*deriv H (x • u)‖≤D/r^N := by
      have pos := nz.trans_le hx.1
      have h := (data (x • u) (by rw [n _ pos.le]; exact pos)
        (by rw [n _ pos.le]; exact hx.2.trans_lt inside)).2
      rw [norm_mul,unit,one_mul]
      rw [n _ pos.le] at h
      exact h.trans (div_le_div_of_nonneg_left dpos (pow_pos nz _) (pow_le_pow_left₀ nz.le hx.1 _))
    have var := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (fun x hx => (drv x hx).hasDerivWithinAt) grad (convex_Icc r ρ)
      (right_mem_Icc.mpr small.le) (left_mem_Icc.mpr small.le)
    have ru : r • u=z := by rw [show u=r⁻¹ • z from rfl,smul_smul,mul_inv_cancel₀ nz.ne',one_smul]
    have bs : ‖H (ρ • u)‖≤B := bd _ (by rw [mem_sphere,dist_zero_right,n _ hr.le])
    have v : ‖H z-H (ρ • u)‖≤D/r^N*ρ := by
      change ‖H (r • u)-H (ρ • u)‖≤_*‖r-ρ‖ at var
      rw [ru,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr small.le)] at var
      exact var.trans (mul_le_mul_of_nonneg_left (by linarith : -(r-ρ)≤ρ) (div_nonneg dpos (pow_nonneg nz.le _)))
    have hh : ‖H z‖≤ |B|+D/r^N*ρ := by
      have tr := norm_sub_norm_le (H z) (H (ρ • u))
      linarith [le_abs_self B]
    have rp : r^N≤1 := pow_le_one₀ nz.le (small.le.trans (min_le_left _ _))
    calc
      ‖z‖^N*‖H z‖ ≤ r^N*(|B|+D/r^N*ρ) := mul_le_mul_of_nonneg_left hh (pow_nonneg nz.le _)
      _ = r^N*|B|+D*ρ := by
        have nr : r^N≠0 := pow_ne_zero _ nz.ne'
        calc
          _ = r^N*|B|+(r^N*(D/r^N))*ρ := by ring
          _ = _ := by rw [mul_div_cancel₀ D nr]
      _ ≤ _ := add_le_add_left ((mul_le_mul_of_nonneg_right rp (abs_nonneg B)).trans_eq (one_mul _)) _
  let C := |B|+D*ρ+1
  have cp : 0<C := by dsimp only [C]; positivity
  apply meromorphic_of_polynomial_real_height hr cp N
    (fun z nz sm => diff z nz (sm.trans inside))
  intro z nz sm
  apply (le_div_iff₀ (pow_pos nz _)).mpr
  have v := radial z nz sm
  calc
    |(H z).re| *‖z‖^N ≤ ‖H z‖*‖z‖^N := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg nz.le _)
    _ ≤ C := by rw [mul_comm]; dsimp only [C]; linarith

/-- A negative derivative order is at most minus two. The primitive then
has order exactly one above that of its derivative. -/
theorem meromorphic_primitive_order_of_negative_derivative {H : ℂ → ℂ} {d : ℤ}
    (hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z)
    (md : MeromorphicAt (deriv H) 0)
    (order : meromorphicOrderAt (deriv H) 0=(d:WithTop ℤ)) (neg : d<0) :
    MeromorphicAt H 0 ∧ d≤ -2 ∧ meromorphicOrderAt H 0=((d+1:ℤ):WithTop ℤ) := by
  have mh := meromorphic_primitive_of_meromorphic_derivative hol md
  have low : meromorphicOrderAt H 0 < 0 := by
    by_contra! ge
    obtain ⟨G,ag,eq⟩ := mh.meromorphicOrderAt_nonneg_iff.mp ge
    have de : deriv H =ᶠ[𝓝[≠] (0:ℂ)] deriv G :=
      (punctured_germ_eventually_local eq).mono fun _ h => h.deriv_eq
    have bound := ag.deriv.meromorphicOrderAt_nonneg
    rw [←meromorphicOrderAt_congr de,order] at bound
    exact (not_le_of_gt neg) (WithTop.coe_le_coe.mp (show ((0:ℤ):WithTop ℤ)≤d from bound))
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp low.ne_top
  have nn : n<0 := WithTop.coe_lt_coe.mp (by rw [hn,WithTop.coe_zero]; exact low)
  have eo := meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=n) (by exact_mod_cast nn.ne) hn.symm
  have nd : d=n-1 := WithTop.coe_injective (order.symm.trans eo)
  refine ⟨mh,by omega,?_⟩
  rw [show d+1=n by omega,hn]

/-- An actual single-valued primitive excludes a simple-pole derivative. -/
theorem meromorphic_derivative_ne_simple_pole {H : ℂ → ℂ}
    (hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z)
    (md : MeromorphicAt (deriv H) 0) : meromorphicOrderAt (deriv H) 0 ≠ ((-1:ℤ):WithTop ℤ) := by
  intro eq
  have bad := (meromorphic_primitive_order_of_negative_derivative hol md eq (by decide)).2.1
  omega

/-- A single-valued primitive of an analytic punctured germ extends
analytically, independently of its arbitrarily specified value at zero. -/
theorem analytic_representative_of_regular_derivative {H : ℂ → ℂ}
    (hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z)
    (md : MeromorphicAt (deriv H) 0) (nonneg : 0≤meromorphicOrderAt (deriv H) 0) :
    ∃ G : ℂ→ℂ, AnalyticAt ℂ G 0 ∧ H =ᶠ[𝓝[≠] (0:ℂ)] G := by
  have mh := meromorphic_primitive_of_meromorphic_derivative hol md
  apply mh.meromorphicOrderAt_nonneg_iff.mp
  by_contra! low
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp low.ne_top
  have nn : n<0 := WithTop.coe_lt_coe.mp (by rw [hn,WithTop.coe_zero]; exact low)
  have eo := meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=n) (by exact_mod_cast nn.ne) hn.symm
  rw [eo] at nonneg
  have bad : (0:ℤ)≤n-1 := WithTop.coe_le_coe.mp (show ((0:ℤ):WithTop ℤ)≤(n-1:ℤ) from nonneg)
  omega

end TwoAxisHelicoid.Paper
