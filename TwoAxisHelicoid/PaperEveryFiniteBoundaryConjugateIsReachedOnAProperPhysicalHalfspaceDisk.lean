import TwoAxisHelicoid.PaperLocalWindowComparisonForcesEveryFiniteHalfplaneHeightAndConjugate
import TwoAxisHelicoid.PaperEveryPhysicallyProperBoundedHeightWindowObeysWeakMaximum
import TwoAxisHelicoid.PaperSignedHalfspaceGeometricSubstripEscapeOnTheActualReparametrizedDisk
import TwoAxisHelicoid.PaperTranslatedLogRadiusIsSubharmonicInTheTrueAxialDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace

/--Every finite boundary conjugate number belongs to the closure of
the normalized holomorphic height of a physically proper halfspace disk.
The parameter is the same true, axially reflected disk throughout. -/
theorem TrueAxisDiameterParameter.all_finite_boundary_windows_of_a_signed_halfspace_are_reached
    {D:Set E3}{m:E3}{t c τ:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)
    (axis:m=e1 ∨ m=e3)(sign:τ=1 ∨ τ= -1)
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (height:∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m)
    (above:∀z∈complexUnitDisk,0<τ*((H z).re-c))
    (closedIn:∀y∈closure D,0<τ*(inner ℝ y m-c)→y∈D) (v:ℝ):
    let F:=fun z:ℂ=>(τ:ℂ)*(H z-(⟨c,v⟩:ℂ))
    AnalyticOnNhd ℂ F complexUnitDisk ∧ (0:ℂ)∈closure (F '' complexUnitDisk) ∧
      ∀z∈complexUnitDisk,0<(F z).re ∧ (F z).re=τ*((H z).re-c) ∧ |(F z).im|=|(H z).im-v|:=by
  intro F
  let W:=fun z=>I*F z
  have fa:AnalyticOnNhd ℂ F complexUnitDisk:=fun z hz=>analyticAt_const.mul ((an z hz).sub analyticAt_const)
  have wa:AnalyticOnNhd ℂ W complexUnitDisk:=fun z hz=>analyticAt_const.mul (fa z hz)
  have re(z:ℂ):(F z).re=τ*((H z).re-c):=by simp [F,mul_re]
  have im(z:ℂ):(W z).im=τ*((H z).re-c):=by simp [W,mul_im,re]
  have pos(z:ℂ)(hz:z∈complexUnitDisk):0<(W z).im:=(im z) ▸ above z hz
  have esc:=h.signed_halfspace_substrips_escape closedIn
  have compare(b:ℝ)(bp:0<b)(e:ℝ)(_be:b<e)(u:ℂ→ℝ)(harm:HarmonicOnNhd u complexUnitDisk)(B δ:ℝ)
      (bd:∀z∈complexUnitDisk,u z≤B)(caps:∀z∈complexUnitDisk,(W z).im∉Ioo b e→u z≤δ):
      ∀z∈complexUnitDisk,u z≤δ:=by
    have box:∃lo hi:ℝ,∀y:ℝ,(y∈Icc lo hi↔τ*(y-c)∈Icc b e) ∧ (y∈Ioo lo hi↔τ*(y-c)∈Ioo b e):=by
      rcases sign with rfl|rfl
      · refine ⟨c+b,c+e,?_⟩
        intro y; simp only [one_mul,mem_Icc,mem_Ioo];constructor <;> constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      · refine ⟨c-e,c-b,?_⟩
        intro y; simp only [neg_one_mul,mem_Icc,mem_Ioo];constructor <;> constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    obtain ⟨lo,hi,boxes⟩:=box
    apply proper_actual_physical_disk_window_has_the_weak_maximum_principle (W:=fun z=>h.W (h.forward z)) (fun z hz=>h.forward_physical_geometry hz) axis (b:=lo) (c:=hi) ?_ harm bd ?_
    · intro T
      obtain ⟨r,r1,far⟩:=esc b e bp T
      exact ⟨r,r1,fun z hz rz win=>far z hz rz ((boxes _).1.mp win)⟩
    · intro z hz out
      apply caps z hz
      rw [im,height z hz]
      exact mt (boxes _).2.mpr out
  have cl:=local_height_window_comparison_forces_the_entire_closed_halfplane wa pos compare 0 (by simp)
  let inv:=fun w:ℂ=> -I*w
  have ct:Continuous inv:=continuous_const.mul continuous_id
  have zero:inv 0∈closure (inv '' (W '' complexUnitDisk)):=image_closure_subset_closure_image ct (mem_image_of_mem inv cl)
  have eq:inv '' (W '' complexUnitDisk)=F '' complexUnitDisk:=by
    rw [image_image]
    apply image_congr
    intro z _
    change -I*(I*F z)=F z
    simp [←mul_assoc]
  rw [eq] at zero
  refine ⟨fa,by simpa [inv] using zero,?_⟩
  intro z hz
  refine ⟨(re z) ▸ above z hz,re z,?_⟩
  rcases sign with rfl|rfl
  · simp [F]
  · simp only [F,ofReal_neg,ofReal_one,neg_one_mul,neg_im,sub_im,abs_neg]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.all_finite_boundary_windows_of_a_signed_halfspace_are_reached
