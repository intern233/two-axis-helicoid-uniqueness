import TwoAxisHelicoid.PaperAngularShellEnergyFromUnsynchronizedRayContacts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric MeasureTheory
open scoped Topology Interval ENNReal ComplexOrder

/-- If all radial lines in a fixed material interval meet a prescribed inner physical ball
arbitrarily close to the ideal edge, proper escape costs divergent actual Dirichlet energy
in the surrounding shell. Neither radial monotonicity nor common radial parameters are assumed. -/
theorem localized_physical_shell_energy_diverges_from_confined_radial_contacts
    {ι:Type*} (f:Filter ι) (X D:ι→ℂ→E3) {A α β r R:ℝ} (ap:0<A) (ab:α<β) (wide:r<R)
    (cx:∀i,ContinuousOn (X i) ((Ioo 0 A) ×ℂ (Icc α β)))
    (cd:∀i,ContinuousOn (D i) ((Ioo 0 A) ×ℂ (Icc α β))) (md:∀i,Measurable (D i))
    (der:∀i,∀y∈Icc α β,∀x∈Ioo (0:ℝ) A,HasDerivAt (fun t:ℝ=>X i ⟨t,y⟩) (D i ⟨x,y⟩) x)
    (escape:∀i,∃l>0,∀x:ℝ,0<x→x<l→∀y∈Icc α β,R≤‖X i ⟨x,y⟩‖)
    (hits:∀δ>0,∀ᶠ i in f,∀y∈Icc α β,∃x∈Ioo (0:ℝ) δ,‖X i ⟨x,y⟩‖≤r):
    ∀C:ℝ,∀ᶠ i in f,ENNReal.ofReal C <
      ∫⁻z in {z∈((Ioo 0 A) ×ℂ (Icc α β))|‖X i z‖∈Icc r R}, ENNReal.ofReal (‖D i z‖^2):=by
  intro C
  let w:=(R-r)^2*(β-α)
  have wp:0<w:=mul_pos (sq_pos_of_pos (sub_pos.mpr wide)) (sub_pos.mpr ab)
  let h:=min (A/2) (w/(|C|+1))
  have cp:0 < |C|+1:=by positivity
  have hp:0<h:=lt_min (half_pos ap) (div_pos wp cp)
  have ha:h<A:=(min_le_left _ _).trans_lt (half_lt_self ap)
  have rhs:C<w/h:=by
    apply lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self C) (lt_add_one _))
    exact (le_div_iff₀ hp).mpr (by rw [mul_comm];exact (le_div_iff₀ cp).mp (min_le_right _ _))
  filter_upwards [hits h hp] with i contact
  obtain ⟨b,bp,far⟩:=escape i
  let l:=min b h/2
  have lp:0<l:=by dsimp [l];positivity
  have lb:l<b:=by dsimp [l];linarith [min_le_left b h]
  have sub:Icc l h⊆Ioo (0:ℝ) A:=fun _ hx=>⟨lp.trans_le hx.1,hx.2.trans_lt ha⟩
  have rect:(Icc l h ×ℂ Icc α β) ⊆ (Ioo 0 A ×ℂ Icc α β):=fun _ hz=>⟨sub hz.1,hz.2⟩
  have lower:=rectangle_local_shell_energy_from_unsynchronized_crossings (X:=X i) (D:=D i) (l:=l) (h:=h)
    hp (show h-l≤h by linarith) wide ((cx i).mono rect) ((cd i).mono rect) (md i)
    (fun y hy x hx=>der i y hy x (sub hx)) (fun y hy=>by
      obtain ⟨x,hx,hit⟩:=contact y hy
      have xl:l≤x:=by
        by_contra! bad
        exact (not_le_of_gt wide) ((far x hx.1 (bad.trans lb) y hy).trans hit)
      exact ⟨x,⟨xl,hx.2.le⟩,hit⟩) (fun y hy=>far l lp lb y hy)
  have inc:{z∈(Icc l h ×ℂ Icc α β)|‖X i z‖∈Icc r R}⊆{z∈(Ioo 0 A ×ℂ Icc α β)|‖X i z‖∈Icc r R}:=fun _ hz=>⟨rect hz.1,hz.2⟩
  apply lt_of_lt_of_le _ (lower.trans (lintegral_mono_set inc))
  rw [←ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hp.le)]
  have eq:(R-r)^2/h*(β-α)=w/h:=by dsimp [w];ring
  rw [eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos wp hp)).mpr rhs
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.localized_physical_shell_energy_diverges_from_confined_radial_contacts
