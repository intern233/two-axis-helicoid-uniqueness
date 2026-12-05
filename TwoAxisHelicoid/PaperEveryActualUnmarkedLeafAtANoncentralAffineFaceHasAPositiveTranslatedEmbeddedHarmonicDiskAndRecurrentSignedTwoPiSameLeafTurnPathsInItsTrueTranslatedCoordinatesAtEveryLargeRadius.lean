import TwoAxisHelicoid.PaperAtEveryPrescribedRadiusBeyondTheAffineFaceSingularityTheActualUnmarkedFaceHasAnEntireRegularRoundCircleAndItsCoherentTrueReturnRowsHaveSignedTwoPiAngularLifts
import TwoAxisHelicoid.PaperNormalTranslationOfTheActualGlobalHarmonicDiskAboveAnyAffineFacePreservesItsEmbeddingProjectionDerivativeAndConjugateAndMakesTheHeightStrictlyPositive
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- A radius, a positive initial height budget, and a nonempty conjugate
window can all be chosen after fixing one translated global harmonic disk
and its single complex height. Every angle and every endpoint uses the
same physical translation of the same original leaf. -/
theorem in_the_true_coordinates_relative_to_any_noncentral_gap_face_one_fixed_embedded_harmonic_disk_has_positive_height_and_each_large_prescribed_circle_has_a_recurrent_signed_turn_orbit_in_every_finite_conjugate_window
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n x:E3}{c:ℝ}
    (central:IsFlatBlowdownPlane D.atlas n 0)(face:IsFlatBlowdownPlane D.atlas n c)(nc:c≠0)
    (xr:x∈D.L\D.P)(xp:c < inner ℝ x n)(gap:∀d∈Ioc c (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    let T:=fun p:E3=>p-c • n
    let Λ:=T '' D.atlas.leaf x
    let P:=concentrationPlaneProjection face.1
    let H:=innerSL ℝ n
    ∃(V:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),
      let W:=T ∘ V
      let ψ:=fun p:E3=>φ (p+c • n)
      Topology.IsEmbedding (fun v:complexUnitDisk=>W (v:ℂ)) ∧ range (fun v:complexUnitDisk=>W (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,fderiv ℝ W v=fderiv ℝ V v ∧ HarmonicAt W v ∧ (inner ℝ (fderiv ℝ W v 1) (fderiv ℝ W v I)=0 ∧ ‖fderiv ℝ W v 1‖=‖fderiv ℝ W v I‖) ∧ Injective (fderiv ℝ W v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=H (W v) ∧ (F v).im=ψ (W v)) ∧
      ContinuousOn ψ Λ ∧ (∀y∈Λ,0<H y) ∧
      ∃w∈D.P,inner ℝ w n=c ∧ (∀v∈D.P,inner ℝ v n=c→v=w) ∧
      ∀R:ℝ,‖P w‖<R→∀δ>0,∀U:Set ℝ,IsOpen U→U.Nonempty→
      ∃(Y:ℕ→E3)(k:ℝ)(γ:ℕ→C(unitInterval,E3)),|k|=2*Real.pi ∧ H (Y 0)<δ ∧
        (∀i,Y i∈Λ ∧ P (Y i)=(R:ℂ) ∧ 0<H (Y i)) ∧ StrictAnti (H ∘ Y) ∧ Tendsto (H ∘ Y) atTop (𝓝 0) ∧
        (∀i,γ i 0=Y i ∧ γ i 1=Y (i+1) ∧ ∀t,γ i t∈Λ ∧ P (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) ∧
        ∃b r:ℝ,0<r ∧ ball b r⊆U ∧ ∀v∈ball b r,∃j:ℕ→ℕ,StrictMono j ∧ Tendsto (fun m=>ψ (Y (j m))) atTop (𝓝 v):=by
  intro T Λ P H
  obtain ⟨V,F,φ,emb,ran,geo,an,rep,cont,rec⟩:=D.on_every_prescribed_regular_circle_about_a_noncentral_affine_face_singularity_one_genuine_oriented_same_leaf_orbit_revisits_an_open_interval_inside_each_prescribed_nonempty_open_conjugate_window central face nc xr xp gap
  refine ⟨V,F,φ,?_⟩
  intro W ψ
  have side:= (a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside face xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
  obtain ⟨physical,embW,ranW,geoW,repW,contW,posW⟩:=translating_a_genuine_embedded_harmonic_disk_by_its_affine_face_offset_preserves_projection_and_conjugate_and_realizes_its_positive_height_excess face.1 c (D.atlas.leaf x) V F φ emb ran geo rep cont (fun y hy=>(real_inner_comm y n) ▸ side y hy)
  refine ⟨embW,ranW,geoW,an,repW,contW,posW,?_⟩
  obtain ⟨w,ws,wh,unique,circles⟩:=D.each_noncentral_flat_face_has_one_actual_pole_and_at_every_radius_strictly_beyond_its_projection_its_entire_origin_centered_physical_circle_is_regular central face nc
  refine ⟨w,ws,wh,unique,?_⟩
  intro R large δ dp U op non
  obtain ⟨σ,circ⟩:=circles R large
  let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
  obtain ⟨η,_,y,budget,marks,disc,lim,hist,b,r,rp,bU,revisit⟩:=rec w ws wh (c:=0) (by simpa using large) σ (fun u=>(circ u).1)
    (fun u=>sub_eq_zero.mpr (circ u).2.1) (fun u=>by simpa only [zero_add] using (circ u).2.2) δ dp U op non
  obtain ⟨k,turn,g,edges⟩:=D.each_oriented_affine_face_round_return_has_actual_marked_continuous_full_turns_with_one_fixed_angular_increment face β y (fun i=>(marks i).1) (fun t=>(circ (τ t)).2.2) hist
  let Y:ℕ→E3:=T ∘ y
  let γ(i:ℕ):C(unitInterval,E3):=⟨T ∘ g i,((continuous_id:Continuous (id:E3→E3)).sub (continuous_const (y:=c • n))).comp (g i).continuous⟩
  have ht(i:ℕ):H (Y i)=inner ℝ n (y i)-c:=(physical (y i)).2
  have heights:H ∘ Y=(fun z:E3=>inner ℝ n z-c) ∘ y:=funext ht
  refine ⟨Y,k,γ,turn,(ht 0).trans_lt budget,?_,heights ▸ disc,heights ▸ lim,?_,b,r,rp,bU,?_⟩
  · intro i
    refine ⟨mem_image_of_mem T (marks i).1,(physical (y i)).1.trans ((marks i).2.1.trans ?_), (ht i).symm ▸ (marks i).2.2⟩
    simpa [Complex.real_smul] using (circ 1).2.2
  · intro i
    refine ⟨congrArg T (edges i).1,congrArg T (edges i).2.1,?_⟩
    intro t
    obtain ⟨land,proj⟩:=(edges i).2.2 t
    exact ⟨mem_image_of_mem T land,(physical (g i t)).1.trans proj⟩
  · intro v hv
    obtain ⟨j,inc,cl⟩:=revisit v hv
    exact ⟨j,inc,by simpa only [ψ,Y,Function.comp_apply,T,sub_add_cancel] using cl⟩
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.in_the_true_coordinates_relative_to_any_noncentral_gap_face_one_fixed_embedded_harmonic_disk_has_positive_height_and_each_large_prescribed_circle_has_a_recurrent_signed_turn_orbit_in_every_finite_conjugate_window
