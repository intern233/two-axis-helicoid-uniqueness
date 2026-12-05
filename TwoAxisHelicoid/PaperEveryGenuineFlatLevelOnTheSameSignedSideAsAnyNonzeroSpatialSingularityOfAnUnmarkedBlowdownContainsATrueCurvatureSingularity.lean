import TwoAxisHelicoid.PaperTheCompleteSetOfPhysicalCurvatureSingularHeightsInEveryGenuineNormalOrientationOfAnUnmarkedBlowdownIsClosed
import TwoAxisHelicoid.PaperAClosedSingularHeightImageAndLocalContinuationAtNonzeroTerminalPointsForceAttainmentOfEverySameSideFlatTarget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A single genuine nonzero spatial singularity on a prescribed side forces
an actual curvature singularity on every genuine flat level on that same
side, regardless of other gaps or singularities elsewhere. A nonzero point
at central height forces this conclusion on both sides. -/
theorem every_genuine_flat_level_on_the_same_signed_side_as_a_nonzero_spatial_singularity_has_its_own_singularity
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (zero:(0:E3)∈S){m:E3}(central:IsFlatBlowdownPlane A m 0){o:E3}(os:o∈S)(nz:o≠0)
    {t:ℝ}(flat:IsFlatBlowdownPlane A m t)
    (side:(0 ≤ inner ℝ o m ∧ 0≤t) ∨ (inner ℝ o m≤0 ∧ t≤0)):
    ∃w∈S,inner ℝ w m=t:=by
  have above(n:E3)(cent:IsFlatBlowdownPlane A n 0){c:ℝ}(face:IsFlatBlowdownPlane A n c)
      (lo:inner ℝ o n<c)(hem:0 ≤ inner ℝ o n ∨ c≤0):∃w∈S,inner ℝ w n=c:=by
    let H:=fun z:E3=>inner ℝ z n
    have closed:=the_whole_singular_height_image_is_closed_in_any_genuine_flat_normal_orientation s fine sh A blow reg hits off face zero
    apply local_singular_continuation_and_closed_heights_attain_a_higher_target_on_the_same_side (H:=H)
      (continuous_id.inner continuous_const) (inner_zero_left n) closed os nz lo hem
    intro w ws wn lt terminal
    obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp terminal
    exact a_genuine_flat_plane_above_a_one_sided_nonzero_singular_endpoint_forces_a_second_genuine_singularity_no_higher_than_that_plane
      s fine sh A blow reg hits off cent ws wn rp (fun z zs near=>inside (mem_ball.mpr near) zs) lt face
  rcases lt_trichotomy (inner ℝ o m) t with lo|e|hi
  · exact above m central flat lo (side.elim (fun p=>Or.inl p.1) (fun p=>Or.inr p.2))
  · exact ⟨o,os,e⟩
  · have cf:IsFlatBlowdownPlane A (-m) 0:=by simpa only [neg_zero] using flat_plane_neg_normal A central
    have hi':inner ℝ o (-m)< -t:=by rw [inner_neg_right];linarith
    have hem:0 ≤ inner ℝ o (-m) ∨ -t≤0:=by
      rw [inner_neg_right]
      exact side.elim (fun p=>Or.inr (neg_nonpos.mpr p.2)) (fun p=>Or.inl (neg_nonneg.mpr p.1))
    obtain ⟨w,ws,hit⟩:=above (-m) cf (flat_plane_neg_normal A flat) hi' hem
    rw [inner_neg_right,neg_inj] at hit
    exact ⟨w,ws,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_flat_level_on_the_same_signed_side_as_a_nonzero_spatial_singularity_has_its_own_singularity
