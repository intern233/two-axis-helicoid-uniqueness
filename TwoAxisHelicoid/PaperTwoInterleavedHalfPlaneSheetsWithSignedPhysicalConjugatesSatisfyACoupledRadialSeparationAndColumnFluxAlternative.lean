import TwoAxisHelicoid.PaperLocalQuadrantSeparationIntegral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

/-- On two interleaved sheets, orient each conjugate by its own graph
orientation. Uniform control of their sum along one column bounds the
radial integral of the two positive one-turn gaps together. -/
theorem interleaved_smooth_heights_with_two_signed_physical_conjugates_force_bounded_radial_separation_or_unbounded_joint_column_flux
    (f g v w:ℂ→ℝ){k p q C:ℝ}(kn:k≠0)(cp:0≤C)
    (order:∀z:ℂ,0<z.re → 0<z.im/k → 0<f (z+k • I) ∧ f (z+k • I)<g z ∧ g z<f z)
    (field:∀(h t:ℂ→ℝ)(σ:ℝ),((h=f ∧ t=v ∧ σ=p) ∨ (h=g ∧ t=w ∧ σ=q)) →
      ∀z:ℂ,0<z.re → 0<z.im/k → ContDiffAt ℝ ∞ h z ∧ ContDiffAt ℝ ∞ t z ∧
        |σ*fderiv ℝ t z 1+fderiv ℝ h z I| ≤ C*Real.exp (-z.re/2) ∧
        |σ*fderiv ℝ t z I-fderiv ℝ h z 1| ≤ C*Real.exp (-z.re/2))
    {x y:ℝ}(hx:2<x)(hy:2<y/k):
    let h:=fun z=>f z+g z
    let t:=fun z=>p*v z+q*w z
    (∃B:ℝ,∀b:ℝ,0≤b → (∫s in (0:ℝ)..b,h ⟨x+s,y⟩-h ((⟨x+s,y⟩:ℂ)+k • I))≤B) ∨
    ∀M:ℝ,∃z:ℂ,z.re=x ∧ 2<z.im/k ∧ M < |t z|:=by
  intro h t
  by_cases bounded:∃M:ℝ,∀z:ℂ,z.re=x → 2<z.im/k → |t z|≤M
  · obtain ⟨M,col⟩:=bounded
    left
    apply local_quadrant_separation_integral_of_flux h t (σ:=1) (C:=C+C) (d:=1/2) kn (Or.inl rfl) hx hy (add_nonneg cp cp) (by norm_num) col
    intro z zx zy
    obtain ⟨sf,sv,fx,fy⟩:=field f v p (Or.inl ⟨rfl,rfl,rfl⟩) z zx zy
    obtain ⟨sg,sw,gx,gy⟩:=field g w q (Or.inr ⟨rfl,rfl,rfl⟩) z zx zy
    obtain ⟨fp,fg,gf⟩:=order z zx zy
    have more:=order (z+k • I) (by simpa using zx) (by
      simp only [Complex.add_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one,add_div,div_self kn]
      linarith)
    have dv:=sv.differentiableAt (by simp)
    have dw:=sw.differentiableAt (by simp)
    have df:=sf.differentiableAt (by simp)
    have dg:=sg.differentiableAt (by simp)
    have du:fderiv ℝ h z=fderiv ℝ f z+fderiv ℝ g z:=df.hasFDerivAt.add dg.hasFDerivAt |>.fderiv
    have dt:fderiv ℝ t z=p • fderiv ℝ v z+q • fderiv ℝ w z:=((dv.hasFDerivAt.const_smul p).add (dw.hasFDerivAt.const_smul q)).fderiv
    refine ⟨sf.add sg,(sv.const_smul p).add (sw.const_smul q),add_pos fp (more.1.trans more.2.1),
      add_lt_add (fg.trans gf) (more.2.2.trans fg),?_,?_⟩
    all_goals rw [dt,du,one_mul];simp only [add_apply,smul_apply,smul_eq_mul]
    · calc
        _ = |(p*fderiv ℝ v z 1+fderiv ℝ f z I)+(q*fderiv ℝ w z 1+fderiv ℝ g z I)|:=by congr 1;ring
        _ ≤ _:=abs_add_le _ _
        _ ≤ _:= (add_le_add fx gx).trans_eq (by rw [add_mul,show -(1/2)*z.re= -z.re/2 by ring])
    · calc
        _ = |(p*fderiv ℝ v z I-fderiv ℝ f z 1)+(q*fderiv ℝ w z I-fderiv ℝ g z 1)|:=by congr 1;ring
        _ ≤ _:=abs_add_le _ _
        _ ≤ _:= (add_le_add fy gy).trans_eq (by rw [add_mul,show -(1/2)*z.re= -z.re/2 by ring])
  · right
    push Not at bounded
    exact bounded
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.interleaved_smooth_heights_with_two_signed_physical_conjugates_force_bounded_radial_separation_or_unbounded_joint_column_flux
