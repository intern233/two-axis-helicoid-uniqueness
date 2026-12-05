import TwoAxisHelicoid.PaperOneFixedPositivePrimaryLeafInEveryFirstMergerHasCentralHotMarksAndOuterLogarithmicBandsOnExactlyTheSameHeightConnectedHorizontalSliceAtCommonShrinkingScales
import TwoAxisHelicoid.PaperEveryPositiveHeightHotMarkSequenceOfOnePrimaryLeafHasAGenuineCommonOriginalSecondaryZoomThroughItsTruePositiveHeightWithEitherAnActualSingularityOrAnOtherwiseNonplanarTrueCenteredLimitDisk
import TwoAxisHelicoid.PaperSimultaneousTrueMaterialSamplingOnEveryBoundedPrimarySupportWindowSendsAnyBoundedRatioAnnularFamilyOnAnExactPhysicalRayToARealPointOfTheSecondaryMaterialTraceOnThatRay
import TwoAxisHelicoid.PaperTheSameOriginalClippedHeightComponentsThroughAnyRemoteSecondaryMaterialSequenceHaveACompactConnectedTraceJoiningItsMarkedPointToTheWindowFrontierAtItsExactLimitingAffineHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_first_merger_has_one_actual_original_secondary_zoom_with_a_positive_hot_singularity_or_nonplanar_true_centered_disk_an_unbounded_horizontal_trace_through_its_center_and_a_full_band_of_outer_original_support_on_the_same_scale
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃n:E3,∃flat:IsFlatBlowdownPlane D.atlas n 0,∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃C>(0:ℝ),∃ε>(0:ℝ),∃K>(1:ℝ),∃J>(1:ℝ),∃η>(0:ℝ),∀δ∈Ioo (0:ℝ) η,
    ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ ∃c v:ℕ→s.carrier,∃z:E3,
      let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
      let b:=fun i=>a i/t i
      let Y:=fun i=>centeredCurvatureDilation s.position (c i) (b i)
      let Z:=fun i q=>coordinateToEuclidean (Y i q)
      let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
      let L:=materialSetTrace D.l (fun i=>range (Z i))
      let α:=inner ℝ z n
      Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>t i*surfaceCurvatureScale (fun q=>a i • s.position q) (c i)) (D.l:Filter ℕ) atTop ∧
      ‖z‖≤C ∧ α∈Icc (1/4:ℝ) 3 ∧ Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 z) ∧
      (∀ᶠ i in (D.l:Filter ℕ),ε/2<surfaceCurvatureScale (Y i) (v i)) ∧
      (z∈S ∨ ∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=z ∧
        (∀ᶠ i in (D.l:Filter ℕ),Q.parameter i 0=v i) ∧ ∀m:E3,‖m‖=1 → ∀h:ℝ,¬HasCenteredOriginalFlatGerm s c b D.l m h z) ∧
      (∀R>0,∃Γ:Set E3,IsCompact Γ ∧ IsConnected Γ ∧ z∈Γ ∧ Γ⊆L∩{q:E3|inner ℝ q n=α} ∧ ∃q∈Γ,dist q z=R) ∧
      ∀u:ℂ,‖u‖=1 → ∀d∈Icc δ (2*δ),∃r∈Icc (α/(K*δ)) (J*(α/(K*δ))),r • (concentrationPlaneInclusion flat.1 u+d • n)∈L:=by
  classical
  obtain ⟨n,flat,w,ws,wh,wu,y,yr,_,_,C,cp,ε,ep,K,kp,J,jp,η,hp,marks⟩:=each_first_merger_has_one_fixed_positive_nonflat_primary_leaf_and_shrinking_scales_with_an_actual_hot_mark_on_the_same_connected_level_as_an_outer_annular_graph_covering_a_full_band_of_directions D
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let P:=concentrationPlaneProjection flat.1
  let E:=concentrationPlaneInclusion flat.1
  let H:=fun q:E3=>inner ℝ q n
  let κ₁:=surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=y))
  refine ⟨n,flat,w,ws,wh,wu,C,cp,ε,ep,K,kp,J,jp,η,hp,?_⟩
  intro δ ds
  have kd:0<K*δ:=mul_pos (zero_lt_one.trans kp) ds.1
  let err:=fun j:ℕ=>((j:ℝ)+1)⁻¹
  have ep'(j:ℕ):0<err j:=by dsimp only [err];positivity
  have seq(j:ℕ):=(((marks δ ds).and_eventually (Ioo_mem_nhdsGT (ep' j))).exists)
  choose T witness using seq
  choose p row using (fun j=>(witness j).1)
  have tp(j):0<T j:=(witness j).2.1
  have tz:Tendsto T atTop (𝓝 0):=by
    apply squeeze_zero (fun j=>(tp j).le) (fun j=>(witness j).2.2.le)
    simpa only [err,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  obtain ⟨k,kg,c,v,z,ow,grow,zb,zh,primary,zoom,heat,sample,disk⟩:=a_shrinking_sequence_of_positive_height_hot_marks_on_one_fixed_primary_leaf_has_a_true_secondary_material_zoom_with_a_genuine_singularity_or_a_nonplanar_centered_disk_at_the_resampled_hot_position D ws wh yr p T tp tz ep (fun j=>(row j).1) (fun j=>(row j).2.1) (fun j=>(row j).2.2.1)
  let t:=fun i=>T (k i)
  let Y:=fun i=>centeredCurvatureDilation s.position (c i) (a i/t i)
  let Z:=fun i q=>coordinateToEuclidean (Y i q)
  let e:=fun i=>err (k i)
  have tip(i):0<t i:=tp _
  have tt:Tendsto t (D.l:Filter ℕ) (𝓝 0):=tz.comp kg
  have et:Tendsto e (D.l:Filter ℕ) (𝓝 0):=by simpa only [e,err,Function.comp_def,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp kg
  have nz:w≠0:=by rintro rfl;rw [norm_zero] at wu;norm_num at wu
  refine ⟨t,tip,tt,c,v,z,ow,grow,zb,zh,zoom,heat,disk,?_,?_⟩
  · intro R Rp
    let V:=closedBall z R
    have trace:=the_same_exact_original_height_components_through_any_remote_secondary_material_sequence_have_a_compact_connected_trace_reaching_the_frontier_at_the_limiting_height s D.marks.positive tip (D.marks.shrinks.mono_left D.finer) tt nz ow zoom (tendsto_const_nhds (x:=n)) (Eventually.of_forall (fun _=>flat.1)) (isCompact_closedBall z R) (closedBall_mem_nhds z Rp)
    obtain ⟨compact,connected,center,⟨q,qm,edge⟩,inside⟩:=trace
    refine ⟨_,compact,connected,center,fun x xm=>⟨(inside xm).1.1,?_⟩,q,qm,?_⟩
    · simpa only [mem_ofPred_eq,real_inner_comm n x,real_inner_comm n z] using (inside xm).2
    · exact mem_sphere.mp (frontier_closedBall_subset_sphere edge)
  · intro u un d dr
    let V:=E u+d • n
    let h:=fun i=>H (p (k i)).position
    let A:=fun i=>(h i/t i)/(K*δ)
    have hlim:Tendsto (fun i=>h i/t i) (D.l:Filter ℕ) (𝓝 (inner ℝ z n)):=by
      have lc:=primary.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))
      apply lc.congr
      intro i
      rw [real_inner_smul_left,inner_sub_left,wh,sub_zero,div_eq_inv_mul]
    have al:Tendsto A (D.l:Filter ℕ) (𝓝 (inner ℝ z n/(K*δ))):=hlim.div_const _
    have apos(i):0≤A i:=div_nonneg (div_nonneg ((div_nonneg (tip i).le (by norm_num) : (0:ℝ)≤t i/4).trans (row (k i)).2.1.1) (tip i).le) kd.le
    have samples:∀ᶠ i in (D.l:Filter ℕ),∀q∈D.L,dist q w≤1 → ∃p:s.carrier,dist (Z i p) ((t i)⁻¹ • (q-w))≤2*e i:=by
      filter_upwards [sample] with i hs q qm small
      exact hs q qm (small.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) (k i)]))
    apply a_true_primary_ray_hit_in_every_shrinking_annulus_passes_to_an_exact_point_on_the_same_ray_of_the_original_secondary_material_trace_with_the_full_limiting_radial_bounds D.l Z tip tt et (zero_lt_one.trans jp).le apos al _ samples
    intro i
    obtain ⟨Γ,_,_,inc,levels,_,z₀,zΓ,_,all⟩:=(row (k i)).2.2.2
    obtain ⟨q,ql,r,rad,coord,height⟩:=all u un d dr
    have inside:=D.atlas.leaf_subset_regular (D.atlas.leaf_subset_regular yr (inc zΓ)) ql
    have id:t i*A i=h i/(K*δ):=by dsimp only [A];field_simp [(tip i).ne',kd.ne',ds.1.ne',(zero_lt_one.trans kp).ne']
    refine ⟨r/t i,⟨(le_div_iff₀ (tip i)).mpr ?_,(div_le_iff₀ (tip i)).mpr ?_⟩,?_⟩
    · rw [mul_comm,id];exact rad.1
    · rw [mul_assoc,mul_comm (A i),id];exact rad.2
    · have ort:E (P (q-w))=(q-w)-inner ℝ (q-w) n • n:=by
        change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm ((normalReferencePlane n).orthogonalProjectionOnto (q-w))):normalReferencePlane n):E3)=_
        rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply];rfl
      have coord':P (q-w)=r • u:=coord
      have hq:inner ℝ (q-w) n=d*r:=by rw [inner_sub_left,wh,sub_zero];exact height
      rw [coord',map_smul,hq] at ort
      change w+(t i*(r/t i)) • (E u+d • n)∈D.L
      rw [mul_div_cancel₀ _ (tip i).ne',smul_add,ort,smul_smul,mul_comm r d]
      convert inside.1 using 1;abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_actual_original_secondary_zoom_with_a_positive_hot_singularity_or_nonplanar_true_centered_disk_an_unbounded_horizontal_trace_through_its_center_and_a_full_band_of_outer_original_support_on_the_same_scale
