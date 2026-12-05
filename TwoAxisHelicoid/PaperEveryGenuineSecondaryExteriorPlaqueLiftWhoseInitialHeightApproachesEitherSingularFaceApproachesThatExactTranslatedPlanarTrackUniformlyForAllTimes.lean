import TwoAxisHelicoid.PaperEveryOriginalContinuousLiftWhoseSeedsApproachTheSameStrictExteriorSlabPointConvergesUniformlyToTheSameGenuineSecondarySpatialTrack
import TwoAxisHelicoid.PaperEveryExteriorInteriorPointOfTheActualSecondarySpatialSupportGeneratesAUniqueMaterialTrackAlongEachEntirePathWithBothEndpointLimitsInTheOpenSlab
import TwoAxisHelicoid.PaperEveryPrescribedContinuousPathOnThePuncturedFaceOfASecondarySlabHasAnExactOriginalMaterialLiftInAnArbitrarilyThinStrictInteriorBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- The limit transport extends to each actual singular face, with
time-uniform convergence in the true spatial metric for all interior starts. -/
theorem canonical_genuine_spatial_path_lifting_in_the_secondary_exterior_extends_uniformly_to_the_actual_punctured_track_on_either_singular_face_as_the_initial_height_tends_to_that_face
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀C:ℝ,0≤C → (∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      ∀v:E3,v=lo ∨ v=hi → ∀ε>0,∃η>0,∀x∈L,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) → |H x-H v|<η →
      ∀F:I→E3,Continuous F → F 0=x → (∀u,P (F u)=P (γ u)) → FollowsActualProjectedLimitDiskGerms s p b D.l P F →
      ∀u,dist (F u) (γ u+(H v-H lo) • n)<ε := by
  classical
  intro o b Y Z S H P L here lo low hi high ordered
  obtain ⟨R,Rp,canon⟩:=arbitrary_actual_original_lifts_with_initial_marks_converging_to_a_strict_secondary_slab_point_converge_uniformly_to_its_unique_spatial_plaque_track D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨r,_,seeds⟩:=all_exterior_strict_interior_secondary_material_trace_points_have_actual_original_marks_converging_on_their_own_exact_projection_fibers D nz wh flat normal p tp tz here lo low hi high ordered
  let R₀:=max R (max (8*r) (dist (P lo) (P hi)+1))
  have r1:R≤R₀:=le_max_left _ _
  have r2:8*r≤R₀:=(le_max_left _ _).trans (le_max_right _ _)
  have r3:dist (P lo) (P hi)+1≤R₀:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R₀,Rp.trans_le r1,?_⟩
  intro γ cγ ext C cp sp v face ε ep
  let β:=fun u:I=>γ u+(H v-H lo) • n
  have cb:Continuous β:=cγ.add continuous_const
  have pb(u:I):P (β u)=P (γ u):=by change P (γ u+_ • n)=_;rw [P.map_add,P.map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero]
  have hb(u:I):H (β u)=H v:=by
    change inner ℝ n (γ u+(H v-H lo) • n)=H v
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
    change H (γ u)+(H v-H lo)=H v
    rw [(ext u).1];ring
  have avoid(u:I):β u≠v:=by
    intro equality
    have ne:P (γ u)=P v:=(pb u).symm.trans (congrArg P equality)
    have far:=r3.trans_lt (ext u).2
    rw [ne] at far
    rcases face with h|h <;> rw [h] at far
    · rw [dist_self] at far
      linarith only [far,show 0≤dist (P lo) (P hi) from dist_nonneg]
    · linarith only [far]
  obtain ⟨η,hp,thin⟩:=an_entire_prescribed_path_in_either_punctured_secondary_singular_face_has_same_sheet_original_material_lifts_with_exact_projection_throughout_in_arbitrarily_thin_strict_interior_bands D nz wh flat normal p tp tz here lo low hi high v face β cb (fun u=>⟨hb u,avoid u⟩) (ε/2) (half_pos ep)
  refine ⟨η,hp,?_⟩
  intro x xin xp band close F cf start trace germs
  obtain ⟨q,hit,exactp⟩:=seeds (γ 0) (ext 0).1 (r2.trans_lt (ext 0).2) x xin xp band
  have paths:=thin x (xp.trans (pb 0).symm) band close q hit (exactp.mono fun _ h=>h.trans (xp.trans (pb 0).symm))
  let Good:=fun i (h:I→s.carrier)=>Continuous h ∧ h 0=q i ∧ ∀u,P (Z i (h u))=P (β u) ∧ H (Z i (h u))∈Ioo (H lo) (H hi) ∧ |H (Z i (h u))-H v|<ε/2
  let f:=fun i=>if h:∃g,Good i g then h.choose else fun _=>q i
  have tracks:∀ᶠ i in (D.l:Filter ℕ),Good i (f i):=by
    filter_upwards [paths] with i h
    have ok:∃g,Good i g:=h
    dsimp only [f];rw [dite_eq_left ok];exact ok.choose_spec
  obtain ⟨G,_,_,_,_,lim,uniq⟩:=canon γ cγ (fun u=>⟨(ext u).1,r1.trans_lt (ext u).2⟩) C cp sp x xp band f
    (hit.congr' (tracks.mono fun i h=>congrArg (Z i) h.2.1.symm)) (tracks.mono fun _ h=>⟨h.1,fun u=>(h.2.2 u).1.trans (pb u)⟩)
  have same:F=G:=uniq F cf start trace germs
  rw [←same] at lim
  intro u
  have hcont:Continuous (fun z:E3=>|H z-H v|):=((continuous_const.inner continuous_id).sub continuous_const).abs
  have low:|H (F u)-H v|≤ε/2:=le_of_tendsto (hcont.continuousAt.tendsto.comp (lim.tendsto_at u)) (tracks.mono fun _ h=>(h.2.2 u).2.2.le)
  have bd:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (F u) (β u)
  change dist (F u) (β u)≤dist (P (F u)) (P (β u))+|H (F u)-H (β u)| at bd
  rw [trace u,pb,dist_self,zero_add,hb] at bd
  exact bd.trans_lt (low.trans_lt (half_lt_self ep))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.canonical_genuine_spatial_path_lifting_in_the_secondary_exterior_extends_uniformly_to_the_actual_punctured_track_on_either_singular_face_as_the_initial_height_tends_to_that_face
