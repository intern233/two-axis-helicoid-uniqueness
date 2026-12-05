import TwoAxisHelicoid.PaperUniformCoreConnectivityPlacesAllBoundedOriginalMarksInOneFixedBlowdownBallComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- No second flat height can occur in an isolated blowdown when physical
points at one fixed proportion of the radius are connected to the core. -/
theorem uniform_physical_core_connectivity_forces_every_flat_height_of_an_isolated_blowdown_to_vanish
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)

    (core : s.carrier) (conn : ∃ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ R ≥ B, ∀ q : s.carrier,
      ‖coordinateToEuclidean (s.position q)‖ < ε * R →
        q ∈ connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 R) core)
    (isolated : ∀ z ∈ S, z = 0) {n : E3} (central : IsFlatBlowdownPlane A n 0)
    {d : ℝ} (flat : IsFlatBlowdownPlane A n d) : d = 0 := by
  let X := coordinateToEuclidean ∘ s.position
  have no_pos (m : E3) (base : IsFlatBlowdownPlane A m 0) (h : ℝ)
      (hp : 0 < h) (plane : IsFlatBlowdownPlane A m h) : False := by
    let x := h • m
    have foot : inner ℝ x m = h := by
      simp [x,real_inner_smul_left,base.1]
    have inL : x ∈ L := plane.2.1 foot
    let K := ‖x‖ + 1
    have bound : ‖x‖ < K := by dsimp [K]; linarith
    obtain ⟨T,_,joined⟩ := uniform_physical_core_connectivity_joins_all_bounded_marks_in_one_fixed_rescaled_ball
      s core conn A.positive (shrinks.mono_left finer) K ((norm_nonneg _).trans_lt bound)
    have trapped := a_positive_flat_level_of_an_isolated_original_blowdown_pins_every_distinguished_bounded_component_below_every_positive_height
      s finer shrinks A blowup regular hits outside core isolated base hp plane T (h/2) (half_pos hp)
    let V := {y : E3 | ‖y‖ < K ∧ h/2 < inner ℝ y m}
    have near : V ∈ 𝓝 x :=
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=m))))).mem_nhds
        ⟨bound,foot.symm ▸ half_lt_self hp⟩
    have witnesses : ∀ᶠ i in (l:Filter ℕ), ∃ q : s.carrier, a i • X q ∈ V := finer (hits x inL V near)
    obtain ⟨i,⟨⟨q,hq⟩,hr⟩,hc⟩ := ((witnesses.and joined).and trapped).exists
    exact hq.2.not_ge (hc q (hr q hq.1)).le
  rcases lt_trichotomy d 0 with neg | eq | pos
  · have base : IsFlatBlowdownPlane A (-n) 0 := by
      simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr central
    exact (no_pos (-n) base (-d) (neg_pos.mpr neg)
      (reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr flat)).elim
  · exact eq
  · exact (no_pos n central d pos flat).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_physical_core_connectivity_forces_every_flat_height_of_an_isolated_blowdown_to_vanish
