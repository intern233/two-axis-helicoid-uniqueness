import TwoAxisHelicoid.PaperEveryHarmonicConformalDiskHasOneExteriorLogarithmicPotentialProperOnEveryClosedHeightWindowInAnyPrescribedFrame
import TwoAxisHelicoid.PaperTheProductOfDistancesToAFiniteSetOfSpatialPolesIsAProperRadiusWithSubharmonicLogOnEveryPhysicalMinimalDisk
import TwoAxisHelicoid.PaperTwoExteriorBarriersAreOnlyNeededLocallyAtTheFiniteHalfplaneFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff BigOperators

/-- Each finite height-conjugate window on the finite face of any
properly embedded physical minimal halfspace disk is represented in a
compact spatial set missing all prescribed finitely many face poles. -/
theorem every_finite_conjugate_face_window_of_a_relatively_closed_physical_minimal_halfspace_disk_revisits_a_compact_set_avoiding_all_prescribed_face_poles
    {D:Set E3}(j:RiemannUnitDisk≃ₜD){Z:ℂ→E3}(agree:∀w,(j w:E3)=Z (w:ℂ))
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    {n:E3}(nu:‖n‖=1){c:ℝ}(above:∀x∈D,c< inner ℝ x n)
    (closed:∀x∈closure D,c< inner ℝ x n → x∈D)
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)(hgt:∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) n)
    (full:closure (H '' complexUnitDisk)=Complex.re ⁻¹' Ici c)
    (v:ℝ)(P:Finset E3)(ne:P.Nonempty)(onFace:∀p∈P,inner ℝ p n=c){d:ℝ}(dp:0<d):
    ∃K:Set E3,IsCompact K ∧ Disjoint K (P:Set E3) ∧
      ∀η>0,∃z∈complexUnitDisk,|(H z).re-c|<η ∧ |(H z).im-v|<d ∧ Z z∈K:=by
  classical
  let r:=fun x:E3=>∏p∈P,‖x-p‖
  obtain ⟨rc,zeros,large,small⟩:=the_product_distance_to_a_nonempty_finite_spatial_set_is_a_continuous_proper_radius P ne
  have hi(z:ℂ)(hz:z∈complexUnitDisk):c< inner ℝ (Z z) n:=above _ ((agree ⟨z,hz⟩) ▸ (j ⟨z,hz⟩).property)
  have off(z:ℂ)(hz:z∈complexUnitDisk)(p:E3)(hp:p∈P):Z z≠p:=by
    intro eq
    have h:=hi z hz
    rw [eq,onFace p hp] at h
    exact (lt_irrefl _) h
  have rp(z:ℂ)(hz:z∈complexUnitDisk):0<r (Z z):=Finset.prod_pos (fun p hp=>norm_pos_iff.mpr (sub_ne_zero.mpr (off z hz p hp)))
  have logsub(z:ℂ)(hz:z∈complexUnitDisk):AnalyticAt ℝ (fun w=>Real.log (r (Z w))) z ∧ 0≤(Δ (fun w=>Real.log (r (Z w)))) z:=
    the_logarithm_of_the_product_distance_to_finitely_many_omitted_poles_is_subharmonic P (fun z hz=>⟨(geo z hz).1,(geo z hz).2.1⟩) off hz
  let J:=fun z:ℂ=>H z-(⟨c,v⟩:ℂ)
  have ja:AnalyticOnNhd ℂ J complexUnitDisk:=fun z hz=>(an z hz).sub analyticAt_const
  have pos(z:ℂ)(hz:z∈complexUnitDisk):0<(J z).re:=by change 0<(H z).re-c;rw [hgt z hz];exact sub_pos.mpr (hi z hz)
  have rel(z:ℂ)(hz:z∈complexUnitDisk):(J z).re=|(H z).re-c|:= (abs_of_pos (pos z hz)).symm
  have incl(z:ℂ)(hz:z∈complexUnitDisk)(low:(J z).re<1):inner ℝ (Z z) n∈Icc c (c+1):=by
    change (H z).re-c<1 at low
    exact ⟨(hi z hz).le,by linarith [hgt z hz]⟩
  let β:=fun w:ℂ=>w-(⟨c,v⟩:ℂ)
  have hit:(⟨c,v⟩:ℂ)∈closure (H '' complexUnitDisk):=by rw [full];exact (le_refl c)
  have contact:(0:ℂ)∈closure (J '' complexUnitDisk):=by
    have cont:Continuous β:=continuous_id.sub continuous_const
    have h:=image_closure_subset_closure_image cont (mem_image_of_mem β hit)
    simpa only [image_image,β,sub_self] using h
  obtain ⟨Q,qc,windows⟩:=every_physical_minimal_disk_has_a_single_proper_exterior_ckmr_potential_on_all_closed_windows_of_any_affine_height geo nu
  obtain ⟨⟨B,out⟩,grow⟩:=windows c (c+1)
  obtain ⟨R,rb⟩:=small B
  have exterior(z:ℂ)(hz:z∈complexUnitDisk)(low:(J z).re<1)(rr:R<r (Z z)):AnalyticAt ℝ (-Q) z ∧ 0≤(Δ (-Q)) z:=
    out z hz (incl z hz low) (lt_of_not_ge (fun lo=>rr.not_ge (rb (Z z) lo)))
  have grows(T:ℝ):∃R:ℝ,∀z∈complexUnitDisk,(J z).re<1 → R<r (Z z) → T<Q z:=by
    obtain ⟨b,hb⟩:=grow T
    obtain ⟨k,hk⟩:=small b
    exact ⟨k,fun z hz low high=>hb z hz (incl z hz low) (lt_of_not_ge (fun lo=>high.not_ge (hk (Z z) lo)))⟩
  have proper(a b:ℝ)(ap:0<a)(_bl:b<1)(T:ℝ):∃σ<1,∀z∈complexUnitDisk,σ<‖z‖→(J z).re∈Icc a b → T<r (Z z):=by
    obtain ⟨B,hb⟩:=large T
    obtain ⟨σ,hσ,out⟩:=spatial_disk_closed_in_open_slab_escapes_each_closed_subslab j agree (fun x=>inner ℝ x n) (continuous_id.inner continuous_const)
      (lo:=c) (hi:=c+b+1) (fun x xc h=>closed x xc h.1) (c+a) (c+b) (by linarith) (by linarith) B
    refine ⟨σ,hσ,?_⟩
    intro z hz ht mid
    change (H z).re-c∈Icc a b at mid
    exact hb (Z z) (out z hz ht ⟨by linarith [mid.1,hgt z hz],by linarith [mid.2,hgt z hz]⟩)
  obtain ⟨ρ,ρp,k,_,each⟩:=local_logarithmic_barriers_force_a_compact_regular_annulus_in_a_halfplane_face_window ja (L:=1) zero_lt_one
    pos contact (r ∘ Z) Q (fun z hz=>rc.continuousAt.comp (geo z hz).1.1.continuousAt)
    rp logsub qc ⟨R,exterior⟩ grows proper dp
  obtain ⟨b,hb⟩:=large k
  let K:=closedBall (0:E3) b ∩ r ⁻¹' Ici ρ
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage rc),Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx xp
    have eq:r x=0:=(zeros x).mpr xp
    exact ρp.not_ge (eq ▸ hx.2)
  · intro η ep
    obtain ⟨z,hz,low,side,rad⟩:=each η ep
    refine ⟨z,hz,rel z hz ▸ low,side,?_,rad.1⟩
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun far=>rad.2.not_gt (hb (Z z) far))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_finite_conjugate_face_window_of_a_relatively_closed_physical_minimal_halfspace_disk_revisits_a_compact_set_avoiding_all_prescribed_face_poles
