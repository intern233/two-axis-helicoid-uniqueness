import TwoAxisHelicoid.PaperTangentConicalFluxBound
import TwoAxisHelicoid.PaperConformalPointwiseFluxChord
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private theorem tangent_bound_of_one_sided_physical_chords
    {Y:ℝ→E3}{H:ℝ→ℝ}{v:E3}{h C:ℝ}(dy:HasDerivAt Y v 0)(dh:HasDerivAt H h 0)
    (near:∀ᶠ t in 𝓝 (0:ℝ),H t-H 0≤C*‖Y t-Y 0‖):h≤C*‖v‖:=by
  apply le_of_tendsto_of_tendsto dh.tendsto_slope_zero_right (tendsto_const_nhds.mul dy.tendsto_slope_zero_right.norm)
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with t pt inc
  have tp:0<t:=pt
  simp only [zero_add,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp)]
  calc
    t⁻¹*(H t-H 0) ≤ t⁻¹*(C*‖Y t-Y 0‖):=mul_le_mul_of_nonneg_left inc (inv_nonneg.mpr tp.le)
    _ = _ :=by ring

/-- At a conical flux extremum the physical tangent plane is close to
the orthogonal complement of the conical height gradient in space. -/
theorem conformal_disk_conical_contact_normal (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(m:E3)(b:ℝ)
    (unit:‖m‖=1)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    {w:ℂ}(hw:w∈complexUnitDisk)(yn:0<‖Z w‖)(yb:‖Z w‖<1)
    {κ slope:ℝ}(lp:0<slope)
    (maximal:let g:=fun y:E3=>inner ℝ y m-κ*‖y‖
      ∀u∈complexUnitDisk,‖Z u‖≤1 → g (Z w)<g (Z u) →
        slope*(g (Z u)-g (Z w)) < |φ (Z w)|-|φ (Z u)|):
    ∀v:ℂ,|inner ℝ (fderiv ℝ Z w v) (m-(κ/‖Z w‖) • Z w)|≤(4/slope)*‖fderiv ℝ Z w v‖:=by
  let A:=fderiv ℝ Z w
  let g(y:E3):=inner ℝ y m-κ*‖y‖
  have dZ:HasFDerivAt Z A w:=((geo _ hw).1.1.differentiableAt (by simp)).hasFDerivAt
  have local₀:∀ᶠ u in 𝓝 w,g (Z u)-g (Z w)≤(4/slope)*‖Z u-Z w‖:=by
    filter_upwards [isOpen_ball.mem_nhds hw,(dZ.continuousAt.norm.tendsto).eventually (gt_mem_nhds yb),
      regular_disk_height_conjugate_local_chord Z F m unit geo an (fun u hu=>(rep _ hu).1) hw] with u hu small chord
    by_cases better:g (Z w)<g (Z u)
    · have mx:=maximal u hu small.le better
      rw [(rep u hu).2,(rep w hw).2,add_sub_add_right_eq_sub,dist_eq_norm] at chord
      have diff:|φ (Z w)|-|φ (Z u)|≤|φ (Z u)-φ (Z w)|:=by
        simpa only [Real.norm_eq_abs,abs_sub_comm] using norm_sub_norm_le (φ (Z w)) (φ (Z u))
      have bd:=mx.le.trans (diff.trans chord)
      change slope*(g (Z u)-g (Z w))≤4*‖Z u-Z w‖ at bd
      rw [div_mul_eq_mul_div,le_div_iff₀ lp]
      rwa [mul_comm]
    · exact (sub_nonpos.mpr (not_lt.mp better)).trans (by positivity)
  have one(v:ℂ):inner ℝ (A v) (m-(κ/‖Z w‖) • Z w)≤(4/slope)*‖A v‖:=by
    let p(t:ℝ):=w+t • v
    have arc:HasDerivAt p v 0:=by
      simpa [p] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add w)
    have p0:p 0=w:=by simp [p]
    let Y(t:ℝ):=Z (p t)
    have dy:HasDerivAt Y (A v) 0:=(p0 ▸ dZ).comp_hasDerivAt 0 arc
    have nz:Y 0≠0:=by change Z (p 0)≠0;rw [p0];exact norm_pos_iff.mp yn
    have dn:HasDerivAt (fun t=>‖Y t‖) (inner ℝ (Y 0) (A v)/‖Y 0‖) 0:=by
      have e:=dy.norm_sq.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))
      simpa only [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)] using e
    have dH:HasDerivAt (fun t=>g (Y t)) (inner ℝ (A v) (m-(κ/‖Z w‖) • Z w)) 0:=by
      have h:HasDerivAt (fun t=>inner ℝ (Y t) m) (inner ℝ (A v) m) 0:=by
        simpa using dy.inner ℝ (hasDerivAt_const (0:ℝ) m)
      convert h.sub (dn.const_mul κ) using 1
      rw [inner_sub_right,real_inner_smul_right]
      change _=_-κ*(inner ℝ (Z (p 0)) (A v)/‖Z (p 0)‖)
      rw [p0,real_inner_comm (Z w) (A v)]
      ring
    apply tangent_bound_of_one_sided_physical_chords dy dH
    have ev:=arc.continuousAt.tendsto.eventually (p0 ▸ local₀)
    filter_upwards [ev] with t ht
    change g (Z (p t))-g (Z (p 0))≤(4/slope)*‖Z (p t)-Z (p 0)‖
    exact ht
  intro v
  refine abs_le.mpr ⟨?_,one v⟩
  have neg:=one (-v)
  rw [map_neg,inner_neg_left,norm_neg] at neg
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conformal_disk_conical_contact_normal
