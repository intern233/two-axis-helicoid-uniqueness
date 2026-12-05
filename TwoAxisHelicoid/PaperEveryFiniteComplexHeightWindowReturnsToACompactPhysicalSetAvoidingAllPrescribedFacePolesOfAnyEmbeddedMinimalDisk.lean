import TwoAxisHelicoid.PaperTheProductOfDistancesToAFiniteSetOfSpatialPolesIsAProperRadiusWithSubharmonicLogOnEveryPhysicalMinimalDisk
import TwoAxisHelicoid.PaperInwardAndOutwardBarriersForceACompactRegularPhysicalRing
import TwoAxisHelicoid.PaperAUnifiedInteriorHolomorphicCoordinateAtEverySlabFaceWindow
import TwoAxisHelicoid.PaperPhysicalClosedSubslabEscapesOnEveryActualDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff BigOperators

/-- In each finite conjugate window the embedded material returns to a
compact spatial set disjoint from any prescribed finite set on the face. -/
theorem each_complex_height_window_of_a_relatively_proper_minimal_disk_in_any_finite_slab_revisits_a_compact_set_avoiding_arbitrarily_many_face_poles
    {D:Set E3}(j:RiemannUnitDisk≃ₜD){Z:ℂ→E3}(agree:∀w,(j w:E3)=Z (w:ℂ))
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖))
    {n:E3}(nu:‖n‖=1){lo hi:ℝ}(slab:∀z∈D,inner ℝ z n∈Ioo lo hi)
    (closed:∀z∈closure D,inner ℝ z n∈Ioo lo hi → z∈D)
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (hgt:∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) n)
    (full:closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi)
    (c v:ℝ)(face:c=lo ∨ c=hi)(P:Finset E3)(ne:P.Nonempty)(onFace:∀p∈P,inner ℝ p n=c)
    {d:ℝ}(dp:0<d):
    ∃K:Set E3,IsCompact K ∧ Disjoint K (P:Set E3) ∧
      ∀η>0,∃z∈complexUnitDisk,|(H z).re-c|<η ∧ |(H z).im-v|<d ∧ Z z∈K:=by
  classical
  let r:=fun x:E3=>∏p∈P,‖x-p‖
  obtain ⟨rc,zeros,large,small⟩:=the_product_distance_to_a_nonempty_finite_spatial_set_is_a_continuous_proper_radius P ne
  have inside(z:ℂ)(hz:z∈complexUnitDisk):inner ℝ (Z z) n∈Ioo lo hi:=slab _ ((agree ⟨z,hz⟩) ▸ (j ⟨z,hz⟩).property)
  have ran(z:ℂ)(hz:z∈complexUnitDisk):(H z).re∈Ioo lo hi:=(hgt z hz).symm ▸ inside z hz
  have len:0<hi-lo:=sub_pos.mpr ((ran 0 (by simp)).1.trans (ran 0 (by simp)).2)
  have off(z:ℂ)(hz:z∈complexUnitDisk)(p:E3)(hp:p∈P):Z z≠p:=by
    intro eq
    have h:=inside z hz
    rw [eq,onFace p hp] at h
    rcases face with rfl|rfl
    · exact (lt_irrefl _) h.1
    · exact (lt_irrefl _) h.2
  have rp(z:ℂ)(hz:z∈complexUnitDisk):0<r (Z z):=Finset.prod_pos (fun p hp=>norm_pos_iff.mpr (sub_ne_zero.mpr (off z hz p hp)))
  have logsub(z:ℂ)(hz:z∈complexUnitDisk):AnalyticAt ℝ (fun w=>Real.log (r (Z w))) z ∧ 0≤(Δ (fun w=>Real.log (r (Z w)))) z:=
    the_logarithm_of_the_product_distance_to_finitely_many_omitted_poles_is_subharmonic P geo off hz
  obtain ⟨Q,qc,out,grow⟩:=every_physical_conformal_disk_in_an_arbitrary_finite_slab_has_a_proper_exterior_ckmr_potential geo nu (0:E3) inside
  obtain ⟨B,bo⟩:=out
  obtain ⟨R,rb⟩:=small B
  have outside(z:ℂ)(hz:z∈complexUnitDisk)(rr:R<r (Z z)):AnalyticAt ℝ (-Q) z ∧ 0≤(Δ (-Q)) z:=by
    apply bo z hz
    change B<‖Z z-0‖
    rw [sub_zero];exact lt_of_not_ge (fun low=>rr.not_ge (rb (Z z) low))
  have grows(T:ℝ):∃R:ℝ,∀z∈complexUnitDisk,R<r (Z z) → T<Q z:=by
    obtain ⟨b,hb⟩:=grow T
    obtain ⟨k,hk⟩:=small b
    exact ⟨k,fun z hz high=>hb z hz (by change b<‖Z z-0‖;rw [sub_zero];exact lt_of_not_ge (fun low=>high.not_ge (hk (Z z) low)))⟩
  obtain ⟨J,ja,contact,values,mids⟩:=centered_inward_complex_height_at_any_finite_face_value an ran full c v face
  have esc:=spatial_disk_closed_in_open_slab_escapes_each_closed_subslab j agree (fun z=>inner ℝ z n) (continuous_id.inner continuous_const) closed
  have proper(a b:ℝ)(ap:0<a)(bl:b<hi-lo)(T:ℝ):∃σ<1,∀z∈complexUnitDisk,σ<‖z‖→(J z).re∈Icc a b → T<r (Z z):=by
    obtain ⟨u,w,ul,wh,incl⟩:=mids a b ap bl
    obtain ⟨B,hb⟩:=large T
    obtain ⟨σ,hσ,out⟩:=esc u w ul wh B
    exact ⟨σ,hσ,fun z hz ht mid=>hb (Z z) (out z hz ht ((hgt z hz) ▸ (incl z hz mid)))⟩
  obtain ⟨ρ,ρp,k,_,each⟩:=two_logarithmic_barriers_force_a_compact_physical_annulus_in_each_face_window ja len
    (fun z hz=>(values z hz).1) contact (r ∘ Z) Q (fun z hz=>rc.continuousAt.comp (geo z hz).1.1.continuousAt)
    rp logsub qc ⟨R,outside⟩ grows proper dp
  obtain ⟨b,hb⟩:=large k
  let K:=closedBall (0:E3) b ∩ r ⁻¹' Ici ρ
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage rc),Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx xp
    have eq:r x=0:=(zeros x).mpr xp
    exact ρp.not_ge (eq ▸ hx.2)
  · intro η ep
    obtain ⟨z,hz,low,side,rad⟩:=each η ep
    refine ⟨z,hz,(values z hz).2.1 ▸ low,(values z hz).2.2 ▸ side,?_,rad.1⟩
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun far=>rad.2.not_gt (hb (Z z) far))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_complex_height_window_of_a_relatively_proper_minimal_disk_in_any_finite_slab_revisits_a_compact_set_avoiding_arbitrarily_many_face_poles
