import TwoAxisHelicoid.PaperEveryPrescribedContinuousPathOnThePuncturedFaceOfASecondarySlabHasAnExactOriginalMaterialLiftInAnArbitrarilyThinStrictInteriorBand
import TwoAxisHelicoid.PaperOnBothPuncturedFacesOfEveryNonemptySecondarySingularHeightGapTheOriginalSurfacesHaveWholeProjectedDisksInArbitrarilyThinStrictInteriorHeightBands
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- No choice of seed is required: a nonempty slab between adjacent
singular heights supplies genuine original lifts of every prescribed
path, with every time in the strict thin band, near either entire face. -/
theorem every_specified_continuous_path_on_either_punctured_face_of_a_nonempty_secondary_singular_gap_has_actual_original_lifts_projecting_exactly_to_it_inside_any_strict_interior_thin_band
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
    let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
    (∀z∈S,H z∉Ioo (H lo) (H hi)) → K.Nonempty → ∀v:E3,v=lo ∨ v=hi →
      ∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H v ∧ γ u≠v) →
      ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃f:I→s.carrier,Continuous f ∧ ∀u,
        P (Z i (f u))=P (γ u) ∧ H (Z i (f u))∈Ioo (H lo) (H hi) ∧ |H (Z i (f u))-H v|<ε := by
  classical
  intro o b Y Z S H P L here lo low hi high K gap ne v face γ cγ reg ε ep
  obtain ⟨η,ηp,track⟩:=an_entire_prescribed_path_in_either_punctured_secondary_singular_face_has_same_sheet_original_material_lifts_with_exact_projection_throughout_in_arbitrarily_thin_strict_interior_bands
    D nz wh flat normal p tp tz here lo low hi high v face γ cγ reg ε ep
  obtain ⟨ρ,ρp,sections⟩:=both_faces_of_a_nonempty_secondary_singular_height_gap_have_whole_original_projected_disks_in_arbitrarily_thin_strict_interior_bands_uniformly_separated_from_both_faces
    D nz wh flat normal p tp tz here lo low hi high gap ne v face (γ 0) (reg 0).1 (reg 0).2
  obtain ⟨a₀,ap,graphs⟩:=sections (η/2) (half_pos ηp)
  let z:=P (γ 0)
  let Good:=fun i (q:s.carrier)=>P (Z i q)=z ∧ H (Z i q)∈Ioo (H lo+a₀) (H hi-a₀) ∧ |H (Z i q)-H v|<η/2
  have seeds:∀ᶠ i in (D.l:Filter ℕ),∃q:s.carrier,Good i q:=by
    filter_upwards [graphs] with i ⟨g,_,law⟩
    exact ⟨g z,law z (mem_ball_self ρp)⟩
  let q:=fun i=>if h:∃q:s.carrier,Good i q then h.choose else p i
  have row:∀ᶠ i in (D.l:Filter ℕ),Good i (q i):=by
    filter_upwards [seeds] with i h
    exact (show Good i (if h':∃q:s.carrier,Good i q then h'.choose else p i) by rw [dite_eq_left h];exact h.choose_spec)
  obtain ⟨x,pr,inside,thin,lim⟩:=original_marks_in_one_exact_projected_fiber_and_a_uniform_strict_height_band_have_a_same_filter_strict_interior_limit D.l (fun i=>Z i (q i)) flat.1 ap row
  filter_upwards [track x pr inside (thin.trans_lt (half_lt_self ηp)) q lim (row.mono fun _ h=>h.1)] with i ⟨f,cf,_,lift⟩
  exact ⟨f,cf,lift⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_specified_continuous_path_on_either_punctured_face_of_a_nonempty_secondary_singular_gap_has_actual_original_lifts_projecting_exactly_to_it_inside_any_strict_interior_thin_band
