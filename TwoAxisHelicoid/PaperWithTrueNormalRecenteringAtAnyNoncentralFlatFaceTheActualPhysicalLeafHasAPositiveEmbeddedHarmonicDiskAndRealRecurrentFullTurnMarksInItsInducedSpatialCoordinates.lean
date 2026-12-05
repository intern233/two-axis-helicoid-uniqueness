import TwoAxisHelicoid.PaperEveryActualUnmarkedLeafAtANoncentralAffineFaceHasAPositiveTranslatedEmbeddedHarmonicDiskAndRecurrentSignedTwoPiSameLeafTurnPathsInItsTrueTranslatedCoordinatesAtEveryLargeRadius
import TwoAxisHelicoid.PaperRecenteredEndLimit
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHarmonicCharts
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- The whole marked-turn alternative, expressed using the true recentered
leaf and its subspace topology. A single parameter disk and conjugate work
for all chosen radii, first heights and test windows. -/
theorem on_a_normally_recentered_noncentral_face_each_actual_gap_leaf_has_a_positive_embedded_harmonic_disk_and_real_recurrent_marked_full_turns_at_each_large_radius
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n x:E3}{c:ℝ}
    (flat:D.flatPlane n 0)(frame:D.center=c • n)(nc:c≠0)
    (xr:x∈D.L\D.P)(xp:0< inner ℝ x n)(gap:∀d∈Ioc (0:ℝ) (inner ℝ x n),¬D.flatPlane n d):
    let Λ:=D.leaf x
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃(W:ℂ→E3)(F:ℂ→ℂ)(ψ:E3→ℝ),
      Topology.IsEmbedding (fun v:complexUnitDisk=>W (v:ℂ)) ∧ range (fun v:complexUnitDisk=>W (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,HarmonicAt W v ∧ (inner ℝ (fderiv ℝ W v 1) (fderiv ℝ W v I)=0 ∧ ‖fderiv ℝ W v 1‖=‖fderiv ℝ W v I‖) ∧ Injective (fderiv ℝ W v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=H (W v) ∧ (F v).im=ψ (W v)) ∧
      ContinuousOn ψ Λ ∧ (∀y∈Λ,0<H y) ∧
      ∃o∈D.P,inner ℝ o n=0 ∧ (∀v∈D.P,inner ℝ v n=0→v=o) ∧
      ∀R:ℝ,‖P o‖<R→∀δ>0,∀U:Set ℝ,IsOpen U→U.Nonempty→
      ∃(Y:ℕ→E3)(k:ℝ)(γ:ℕ→C(unitInterval,E3)),|k|=2*Real.pi ∧ H (Y 0)<δ ∧
        (∀i,Y i∈Λ ∧ P (Y i)=(R:ℂ) ∧ 0<H (Y i)) ∧ StrictAnti (H ∘ Y) ∧ Tendsto (H ∘ Y) atTop (𝓝 0) ∧
        (∀i,γ i 0=Y i ∧ γ i 1=Y (i+1) ∧ ∀t,γ i t∈Λ ∧ P (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) ∧
        ∃b r:ℝ,0<r ∧ ball b r⊆U ∧ ∀v∈ball b r,∃j:ℕ→ℕ,StrictMono j ∧ Tendsto (fun m=>ψ (Y (j m))) atTop (𝓝 v):=by
  intro Λ P H
  have offset:inner ℝ D.center n=c:=by rw [frame,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1];ring
  have face:IsFlatBlowdownPlane D.raw.atlas n c:=by simpa only [flatPlane,zero_add,offset] using flat
  have high:c < inner ℝ (x+D.center) n:=by rw [inner_add_left,offset];linarith only [xp]
  have gap':∀d∈Ioc c (inner ℝ (x+D.center) n),¬IsFlatBlowdownPlane D.raw.atlas n d:=by
    intro d hd fd
    have up:=hd.2
    rw [inner_add_left,offset] at up
    apply gap (d-c) ⟨sub_pos.mpr hd.1,by linarith only [up]⟩
    change IsFlatBlowdownPlane D.raw.atlas n (d-c+inner ℝ D.center n)
    rwa [offset,sub_add_cancel]
  have same:((fun v:E3=>v-c • n) '' D.raw.atlas.leaf (x+D.center))=Λ:=by
    ext y
    constructor
    · rintro ⟨v,vl,rfl⟩
      change v-c • n+D.center∈D.raw.atlas.leaf (x+D.center)
      simpa only [frame,sub_add_cancel] using vl
    · intro hy
      exact ⟨y+D.center,hy,by change y+D.center-c • n=y; rw [frame,add_sub_cancel_right]⟩
  obtain ⟨V,F,φ,emb,ran,geo,an,rep,cont,pos,w,ws,wh,unique,recurs⟩:=D.raw.in_the_true_coordinates_relative_to_any_noncentral_gap_face_one_fixed_embedded_harmonic_disk_has_positive_height_and_each_large_prescribed_circle_has_a_recurrent_signed_turn_orbit_in_every_finite_conjugate_window (D.original_central_plane_parallel_to_a_recentered_flat_face flat) face nc xr high gap'
  rw [same] at ran cont pos recurs
  refine ⟨(fun v:E3=>v-c • n) ∘ V,F,(fun v:E3=>φ (v+c • n)),emb,ran,fun z hz=>(geo z hz).2,an,rep,cont,pos,w-D.center,?_,?_,?_,?_⟩
  · change w-D.center+D.center∈D.raw.P
    rwa [sub_add_cancel]
  · rw [inner_sub_left,wh,offset,sub_self]
  · intro v vs vh
    have eq:=unique (v+D.center) vs (by rw [inner_add_left,vh,zero_add,offset])
    rw [←eq,add_sub_cancel_right]
  · intro R big
    have pr:P (w-D.center)=P w:=by
      rw [map_sub,frame,map_smul,show P n=0 from (concentrationPlaneProjection_properties flat.1).2.1,smul_zero,sub_zero]
    rw [pr] at big
    exact recurs R big
end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.on_a_normally_recentered_noncentral_face_each_actual_gap_leaf_has_a_positive_embedded_harmonic_disk_and_real_recurrent_marked_full_turns_at_each_large_radius
