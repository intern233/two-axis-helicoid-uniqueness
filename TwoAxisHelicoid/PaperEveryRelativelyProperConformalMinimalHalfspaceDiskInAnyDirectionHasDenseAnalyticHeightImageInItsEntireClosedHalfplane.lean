import TwoAxisHelicoid.PaperEveryFiniteBoundaryConjugateIsReachedOnAProperPhysicalHalfspaceDisk
import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem linear_isometries_preserve_full_physical_harmonic_conformal_disk_geometry
    (O:E3≃ₗᵢ[ℝ]E3){Z:ℂ→E3}{z:ℂ}(geo:HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)):
    let Y:=O ∘ Z
    HarmonicAt Y z ∧ (inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧ Injective (fderiv ℝ Y z):=by
  intro Y
  let T:=O.toContinuousLinearEquiv.toContinuousLinearMap
  have der:fderiv ℝ Y z=T.comp (fderiv ℝ Z z):=(T.hasFDerivAt.comp z (geo.1.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  refine ⟨geo.1.comp_CLM T,?_,?_⟩
  · rw [der]
    change inner ℝ (O (fderiv ℝ Z z 1)) (O (fderiv ℝ Z z I))=0 ∧ ‖O (fderiv ℝ Z z 1)‖=‖O (fderiv ℝ Z z I)‖
    simpa only [O.inner_map_map,O.norm_map] using geo.2.1
  · rw [der];exact O.injective.comp geo.2.2

/-- Relative properness on just the open side of a single finite face
forces the full supporting closed half-plane as complex height image
closure. Both the physical disk and its height may be unbounded. -/
theorem every_relatively_closed_physical_minimal_halfspace_disk_has_an_analytic_height_with_its_entire_closed_complex_halfplane
    {D:Set E3}(j:RiemannUnitDisk≃ₜD){Z:ℂ→E3}(agree:∀w,(j w:E3)=Z (w:ℂ))
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    {n:E3}(nu:‖n‖=1){c:ℝ}(above:∀x∈D,c< inner ℝ x n)
    (closed:∀x∈closure D,c< inner ℝ x n → x∈D):
    ∃H:ℂ→ℂ,AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) n) ∧
      closure (H '' complexUnitDisk)=Complex.re ⁻¹' Ici c:=by
  let h:=fun z:ℂ=>inner ℝ (Z z) n
  have hh:HarmonicOnNhd h (ball (0:ℂ) 1):=by
    intro z hz
    have eq:h=(innerSL ℝ n) ∘ Z:=funext (fun w=>real_inner_comm n (Z w))
    rw [eq];exact (geo _ hz).1.comp_CLM _
  obtain ⟨H,an,he⟩:=hh.exists_analyticOnNhd_ball_re_eq
  have height(z:ℂ)(hz:z∈complexUnitDisk):(H z).re=inner ℝ (Z z) n:=he hz
  have high(z:ℂ)(hz:z∈complexUnitDisk):c<(H z).re:=by rw [height z hz];exact above _ ((agree ⟨z,hz⟩) ▸ (j ⟨z,hz⟩).property)
  refine ⟨H,an,height,Subset.antisymm (closure_minimal (by rintro _ ⟨z,hz,rfl⟩;exact (high z hz).le) (isClosed_Ici.preimage continuous_re)) ?_⟩
  obtain ⟨O,align⟩:=exists_isometry_with_prescribed_third_coordinate n nu
  let Y:=O ∘ Z
  have orient(z:ℂ):inner ℝ (Y z) e3=inner ℝ (Z z) n:=(inner_e3 _).trans (align _)
  let W:=fun z=>I*(H z-(c:ℂ))
  have anW:AnalyticOnNhd ℂ W complexUnitDisk:=fun z hz=>analyticAt_const.mul ((an z hz).sub analyticAt_const)
  have im(z:ℂ):(W z).im=(H z).re-c:=by simp [W]
  have pos(z:ℂ)(hz:z∈complexUnitDisk):0<(W z).im:=by rw [im];exact sub_pos.mpr (high z hz)
  have comp(b:ℝ)(bp:0<b)(e:ℝ)(_be:b<e)(u:ℂ→ℝ)(harm:HarmonicOnNhd u complexUnitDisk)(B δ:ℝ)
      (bd:∀z∈complexUnitDisk,u z≤B)(caps:∀z∈complexUnitDisk,(W z).im∉Ioo b e → u z≤δ):
      ∀z∈complexUnitDisk,u z≤δ:=by
    apply proper_actual_physical_disk_window_has_the_weak_maximum_principle (W:=Y)
      (fun z hz=>linear_isometries_preserve_full_physical_harmonic_conformal_disk_geometry O (geo z hz)) (Or.inr rfl) (b:=c+b) (c:=c+e) ?_ harm bd ?_
    · intro T
      obtain ⟨r,hr,far⟩:=spatial_disk_closed_in_open_slab_escapes_each_closed_subslab j agree (fun x=>inner ℝ x n)
        (continuous_id.inner continuous_const) (lo:=c) (hi:=c+e+1) (fun x xc h=>closed x xc h.1)
        (c+b) (c+e) (by linarith) (by linarith) T
      exact ⟨r,hr,fun z hz rz hw=>by simpa only [Y,Function.comp_apply,O.norm_map] using far z hz rz ((orient z) ▸ hw)⟩
    · intro z hz out
      apply caps z hz
      rw [im,height z hz]
      intro good
      rw [orient] at out
      exact out ⟨by linarith [good.1],by linarith [good.2]⟩
  let B:=fun w:ℂ=> -I*w+(c:ℂ)
  have ct:Continuous B:=continuous_const.mul continuous_id |>.add continuous_const
  have eq:B '' (W '' complexUnitDisk)=H '' complexUnitDisk:=by
    rw [image_image]
    apply image_congr
    intro z _
    change -I*(I*(H z-(c:ℂ)))+(c:ℂ)=H z
    simp [←mul_assoc]
  intro v hv
  have vp:0≤(I*(v-(c:ℂ))).im:=by simpa using hv
  have cl:=local_height_window_comparison_forces_the_entire_closed_halfplane anW pos comp _ vp
  have trans:=image_closure_subset_closure_image ct (mem_image_of_mem B cl)
  rw [eq] at trans
  simpa [B,←mul_assoc] using trans
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.linear_isometries_preserve_full_physical_harmonic_conformal_disk_geometry
#print axioms TwoAxisHelicoid.Paper.every_relatively_closed_physical_minimal_halfspace_disk_has_an_analytic_height_with_its_entire_closed_complex_halfplane
