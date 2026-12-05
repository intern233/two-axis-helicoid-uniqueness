import Mathlib.Analysis.Complex.HasPrimitives
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric MeasureTheory
open scoped Topology Interval

private def rectFlux (f:ℂ→ℂ)(a b c d:ℝ):ℂ:=
    (∫ x:ℝ in a..b,f (x+c*I))-(∫ x:ℝ in a..b,f (x+d*I))+
    I • (∫ y:ℝ in c..d,f (b+y*I))-I • (∫ y:ℝ in c..d,f (a+y*I))

private theorem closed_rectangle_flux_zero_off_seam {U:Set ℂ}{f:ℂ→ℂ}
    (cont:ContinuousOn f U)(diff:∀z∈U,z.re≠0→DifferentiableAt ℂ f z)
    (a b c d:ℝ)(ab:a≤b)(within:Icc a b ×ℂ [[c,d]] ⊆ U)
    (away:∀t∈Ioo a b,t≠0):rectFlux f a b c d=0:=by
  let z:ℂ:=⟨a,c⟩
  let w:ℂ:=⟨b,d⟩
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
  · exact cont.mono (by simpa [z,w,uIcc_of_le ab] using within)
  · intro x hx
    change x.re∈Ioo (min a b) (max a b) ∧ x.im∈Ioo (min c d) (max c d) at hx
    rw [min_eq_left ab,max_eq_right ab] at hx
    exact (diff x (within ⟨⟨hx.1.1.le,hx.1.2.le⟩,hx.2.1.le,hx.2.2.le⟩) (away _ hx.1)).differentiableWithinAt

private theorem rect_flux_splits_at_vertical_seam {U:Set ℂ}{f:ℂ→ℂ}(cont:ContinuousOn f U)
    (a b c d:ℝ)(ab:a≤0)(bb:0≤b)(within:Icc a b ×ℂ [[c,d]] ⊆ U):
    rectFlux f a b c d=rectFlux f a 0 c d+rectFlux f 0 b c d:=by
  have hor (y:ℝ)(hy:y∈[[c,d]])(h k:ℝ)(al:a≤h)(hk:h≤k)(kb:k≤b):
      IntervalIntegrable (fun x:ℝ=>f (x+y*I)) volume h k:=by
    apply ContinuousOn.intervalIntegrable
    apply cont.comp (show Continuous (fun x:ℝ=>(x:ℂ)+(y:ℂ)*I) by fun_prop).continuousOn
    intro x hx
    rw [uIcc_of_le hk] at hx
    apply within
    simpa only [mem_reProdIm,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,neg_zero,zero_add,add_zero] using (show x∈Icc a b ∧ y∈[[c,d]] from ⟨⟨al.trans hx.1,hx.2.trans kb⟩,hy⟩)
  have split(y:ℝ)(hy:y∈[[c,d]]): (∫ x:ℝ in a..0,f (x+y*I))+(∫ x:ℝ in 0..b,f (x+y*I))=(∫ x:ℝ in a..b,f (x+y*I)):=
    intervalIntegral.integral_add_adjacent_intervals (hor y hy a 0 le_rfl ab bb) (hor y hy 0 b ab bb le_rfl)
  unfold rectFlux
  rw [←split c left_mem_uIcc,←split d right_mem_uIcc]
  abel

/-- A continuous function on an open plane domain that is holomorphic
off a straight seam is holomorphic across the seam. -/
theorem holomorphic_across_a_vertical_seam_of_continuous_matching {U:Set ℂ}
    (op:IsOpen U){f:ℂ→ℂ}(cont:ContinuousOn f U)(diff:∀z∈U,z.re≠0→DifferentiableAt ℂ f z):
    DifferentiableOn ℂ f U:=by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn op).mp
  refine ⟨?_,cont⟩
  intro z w rec
  rw [←add_eq_zero_iff_eq_neg]
  wlog order:z.re≤w.re generalizing z w
  · rw [add_comm];exact this w z (by simpa [Rectangle,uIcc_comm] using rec) (le_of_not_ge order)
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  change rectFlux f z.re w.re z.im w.im=0
  have box:Icc z.re w.re ×ℂ [[z.im,w.im]] ⊆ U:=by simpa [Rectangle,uIcc_of_le order] using rec
  by_cases mid:(0:ℝ)∈Icc z.re w.re
  · have left:Icc z.re 0 ×ℂ [[z.im,w.im]]⊆U:=fun x hx=>box ⟨⟨hx.1.1,hx.1.2.trans mid.2⟩,hx.2⟩
    have right:Icc 0 w.re ×ℂ [[z.im,w.im]]⊆U:=fun x hx=>box ⟨⟨mid.1.trans hx.1.1,hx.1.2⟩,hx.2⟩
    rw [rect_flux_splits_at_vertical_seam cont _ _ _ _ mid.1 mid.2 box,
      closed_rectangle_flux_zero_off_seam cont diff _ _ _ _ mid.1 left (fun _ x=>x.2.ne),
      closed_rectangle_flux_zero_off_seam cont diff _ _ _ _ mid.2 right (fun _ x=>x.1.ne'),zero_add]
  · apply closed_rectangle_flux_zero_off_seam cont diff _ _ _ _ order box
    rintro t ht rfl;exact mid ⟨ht.1.le,ht.2.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.holomorphic_across_a_vertical_seam_of_continuous_matching
