import TwoAxisHelicoid.PaperARealAndImaginaryQuadraticMomentDifferenceIsConstantAcrossAnyHolomorphicAnnularCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Complex MeasureTheory
open scoped Topology

/-- Relative to the squared physical radius of the entire material circle,
the angular second moment of the true axial height tends to zero. Each
actual circle is included, without a subsequence or an averaging of radii. -/
theorem uniformly_sublinear_imaginary_part_forces_vanishing_real_quadratic_mass_on_all_concentric_circles
    {r R:ℝ}(rp:0<r)(rr:r<R)(H:ℂ→ℂ)(d:ℂ→ℝ)
    (hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cont:ContinuousOn d {z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (escape:∀D:ℝ,∃v>r,∀z:ℂ,r<‖z‖→‖z‖<v→D<d z)
    (small:∀ε>0,∃v>r,∀z:ℂ,r<‖z‖→‖z‖<v→|(H z).im| < ε*d z):
    let A:=fun u:ℝ=>Real.circleAverage (fun z=> d z^2) 0 u
    let B:=fun u:ℝ=>Real.circleAverage (fun z=>(H z).re^2) 0 u
    (∀D:ℝ,∃v∈Ioc r R,∀u∈Ioo r v,D≤A u) ∧
    ∀ε>0,∃v∈Ioc r R,∀u∈Ioo r v,0<A u ∧ 0≤B u/A u ∧ B u/A u<ε:=by
  intro A B
  have contained(u:ℝ)(hu:u∈Ioo r R):sphere (0:ℂ) u⊆{z:ℂ|r<‖z‖ ∧ ‖z‖<R}:=by
    intro z hz
    change r<‖z‖ ∧ ‖z‖<R
    rw [mem_sphere_zero_iff_norm.mp hz];exact hu
  have di(u:ℝ)(hu:u∈Ioo r R):CircleIntegrable (fun z=>d z^2) 0 u:=
    ((cont.mono (contained u hu)).pow 2).circleIntegrable (rp.trans hu.1).le
  have lower(D:ℝ):∃v∈Ioc r R,∀u∈Ioo r v,D≤A u:=by
    obtain ⟨v,rv,far⟩:=escape (max D 1)
    refine ⟨min v R,⟨lt_min rv rr,min_le_right _ _⟩,?_⟩
    intro u hu
    have full:u∈Ioo r R:=⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
    rw [←Real.circleAverage_const D (0:ℂ) u]
    apply Real.circleAverage_mono (circleIntegrable_const _ _ _) (di u full)
    intro z hz
    rw [abs_of_pos (rp.trans hu.1)] at hz
    have zs:=mem_sphere_zero_iff_norm.mp hz
    have h:=far z (zs.symm ▸ hu.1) (zs.symm ▸ hu.2.trans_le (min_le_left _ _))
    nlinarith only [h,le_max_left D 1,le_max_right D 1,sq_nonneg (d z-1)]
  refine ⟨lower,?_⟩
  obtain ⟨C,mean⟩:=the_angular_mean_of_squared_real_height_minus_squared_conjugate_height_is_constant rp rr hol
  intro ε ep
  let η:=min 1 (ε/4)
  have hp:0<η:=lt_min zero_lt_one (by positivity)
  have one:η≤1:=min_le_left _ _
  have he:η≤ε/4:=min_le_right _ _
  obtain ⟨u,ur,smallI⟩:=small η hp
  obtain ⟨v,hv,large⟩:=lower (max 1 (|C|/η))
  refine ⟨min u v,⟨lt_min ur hv.1,(min_le_right _ _).trans hv.2⟩,?_⟩
  intro t ht
  have tv:t∈Ioo r v:=⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have tr:t∈Ioo r R:=⟨ht.1,tv.2.trans_le hv.2⟩
  have av:=large t tv
  have pos:0<A t:=zero_lt_one.trans_le ((le_max_left _ _).trans av)
  have cap:|C|≤η*A t:=by
    have h:|C|/η≤A t:=(le_max_right _ _).trans av
    simpa only [mul_comm (A t) η] using (div_le_iff₀ hp).mp h
  have integ:CircleIntegrable (fun z=>(H z).im^2) 0 t:=
    ((Complex.continuous_im.comp_continuousOn (hol.continuousOn.mono (contained t tr))).pow 2).circleIntegrable (rp.trans ht.1).le
  have rhs:CircleIntegrable (fun z=>η^2 • d z^2) 0 t:=(di t tr).const_smul (a:=η^2)
  have square:Real.circleAverage (fun z=>(H z).im^2) 0 t≤η^2*A t:=by
    change _≤η^2 • Real.circleAverage (fun z=>d z^2) 0 t
    rw [←Real.circleAverage_fun_smul]
    apply Real.circleAverage_mono integ rhs
    intro z hz
    rw [abs_of_pos (rp.trans ht.1)] at hz
    have zs:=mem_sphere_zero_iff_norm.mp hz
    have bound:=smallI z (zs.symm ▸ ht.1) (zs.symm ▸ ht.2.trans_le (min_le_left _ _))
    simpa only [sq_abs,mul_pow,smul_eq_mul] using pow_le_pow_left₀ (abs_nonneg _) bound.le 2
  have hg:=mean t tr
  change B t-_=_ at hg
  have nonneg:0≤B t:=Real.circleAverage_nonneg_of_nonneg (fun z _=>sq_nonneg _)
  refine ⟨pos,div_nonneg nonneg pos.le,(div_lt_iff₀ pos).mpr ?_⟩
  have h2:η^2≤η:=by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr one)]
  have cLe:= (le_abs_self C).trans cap
  nlinarith only [hg,square,cLe,mul_le_mul_of_nonneg_right h2 pos.le,mul_le_mul_of_nonneg_right he pos.le,mul_pos ep pos]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniformly_sublinear_imaginary_part_forces_vanishing_real_quadratic_mass_on_all_concentric_circles
