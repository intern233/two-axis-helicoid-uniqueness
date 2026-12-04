import TwoAxisHelicoid.PaperConformalRectangleShellEnergy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric MeasureTheory
open scoped Topology ENNReal ComplexOrder

/-- In a finite-width strip, any uniformly escaping conformal
parametrization has divergent normalized shell energy INSIDE the
fixed angular strip, at every sufficiently large physical radius. -/
theorem every_angular_strip_has_divergent_shell_energy (X D:ℂ→E3) {A α β:ℝ} (ap:0<A) (ab:α<β)
    (cx:ContinuousOn X ((Ioo 0 A) ×ℂ (Icc α β))) (cd:ContinuousOn D ((Ioo 0 A) ×ℂ (Icc α β)))
    (md:Measurable D)
    (der:∀y∈Icc α β,∀x∈Ioo (0:ℝ) A,HasDerivAt (fun z:ℝ=>X ⟨z,y⟩) (D ⟨x,y⟩) x)
    (esc:∀B:ℝ,∃δ:ℝ,0<δ ∧ ∀z:ℂ,0<z.re→z.re<δ→z.im∈Icc α β→B<‖X z‖)
    {t:ℝ} (ht:1<t) (C:ℝ):
    ∀ᶠ R:ℝ in atTop,ENNReal.ofReal (C*R^2) <
      ∫⁻z in {z∈((Ioo 0 A) ×ℂ (Icc α β)) | ‖X z‖∈Icc R (t*R)},ENNReal.ofReal (‖D z‖^2) := by
  let w:=(t-1)^2*(β-α)
  have wp:0<w:=mul_pos (sq_pos_of_pos (sub_pos.mpr ht)) (sub_pos.mpr ab)
  let d:=min (A/2) (w/(|C|+1))
  have cp:0 < |C|+1:=by positivity
  have dp:0<d:=lt_min (by positivity) (div_pos wp cp)
  have da:d<A:=(min_le_left ..).trans_lt (by linarith)
  have wd:(|C|+1)*d≤w:=by
    rw [mul_comm]
    exact (le_div_iff₀ cp).mp (min_le_right _ _)
  let e (y:ℝ):ℂ:=⟨d,y⟩
  have ce:Continuous e:=by
    have eq:e=fun y:ℝ=>(d:ℂ)+(y:ℂ)*I:=by funext y;exact (Complex.re_add_im ⟨d,y⟩).symm
    rw [eq];fun_prop
  have cs:ContinuousOn (X ∘ e) (Icc α β):=cx.comp ce.continuousOn (fun _ hy=>⟨⟨dp,da⟩,hy⟩)
  obtain ⟨B,bound⟩:=isCompact_Icc.exists_bound_of_continuousOn cs
  filter_upwards [eventually_gt_atTop (max B 0)] with R above
  have rp:0<R:=(le_max_right _ _).trans_lt above
  have scale:R<t*R:=by simpa using mul_lt_mul_of_pos_right ht rp
  obtain ⟨δ,gp,far⟩:=esc (t*R)
  let l:=min δ d/2
  have lp:0<l:=by dsimp [l];positivity
  have ld:l<d:=by dsimp [l];linarith [min_le_right δ d]
  have lg:l<δ:=by dsimp [l];linarith [min_le_left δ d]
  have sx:Icc l d⊆Ioo (0:ℝ) A:=fun _ h=>⟨lp.trans_le h.1,h.2.trans_lt da⟩
  have sub:((Icc l d) ×ℂ (Icc α β))⊆((Ioo 0 A) ×ℂ (Icc α β)):=fun _ hz=>⟨sx hz.1,hz.2⟩
  have lower:=rectangle_shell_energy_from_every_ray (X:=X) (D:=D) ld.le dp (show d-l≤d by linarith) scale
    (cx.mono sub) (cd.mono sub) md (fun y hy x hx=>der y hy x (sx hx))
    (fun y hy=>(bound y hy).trans ((le_max_left _ _).trans above.le)) (fun y hy=>(far ⟨l,y⟩ lp lg hy).le)
  have inc:{z∈((Icc l d) ×ℂ (Icc α β))|‖X z‖∈Icc R (t*R)}⊆{z∈((Ioo 0 A) ×ℂ (Icc α β))|‖X z‖∈Icc R (t*R)}:=fun _ hz=>⟨sub hz.1,hz.2⟩
  apply lt_of_lt_of_le _ (lower.trans (lintegral_mono_set inc))
  rw [←ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) dp.le)]
  have id:(t*R-R)^2/d*(β-α)=R^2*(w/d):=by dsimp [w];ring
  rw [id]
  have cc:C<w/d:=lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self C) (lt_add_one _)) ((le_div_iff₀ dp).mpr wd)
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (sq_pos_of_pos rp) (div_pos wp dp))).mpr
  rw [mul_comm C]
  exact mul_lt_mul_of_pos_left cc (sq_pos_of_pos rp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_angular_strip_has_divergent_shell_energy

