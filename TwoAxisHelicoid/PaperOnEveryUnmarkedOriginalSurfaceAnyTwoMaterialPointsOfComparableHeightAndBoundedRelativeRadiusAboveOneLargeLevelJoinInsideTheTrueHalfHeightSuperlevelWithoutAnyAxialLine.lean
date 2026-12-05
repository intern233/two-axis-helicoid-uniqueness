import TwoAxisHelicoid.PaperOnEveryOriginalUnmarkedSurfaceAllPointsInAnyFixedBoundedRescaledWindowStrictlyAboveAPositiveOrZeroHeightFloorAreInOneTrueOriginalSuperlevelComponentAtEveryLargeScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

theorem any_two_sufficiently_high_material_marks_within_one_fixed_multiple_of_the_same_positive_height_scale_of_an_unmarked_original_surface_join_above_half_that_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(K:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let h:=fun p=>inner ℝ (X p) m
    ∃T>0,∀t:ℝ,T≤t → ∀p q:s.carrier,‖X p‖≤K*t → ‖X q‖≤K*t →
      t≤h p → t≤h q → q∈connectedComponentIn {w:s.carrier|t/2<h w} p:=by
  intro X h
  obtain ⟨δ,dp,capture⟩:=all_original_material_above_a_fixed_positive_margin_in_any_bounded_window_of_every_sufficiently_far_scale_of_an_unmarked_surface_joins_above_the_original_lower_floor s normal mu fixed K (1/2) 1 (by norm_num) (by norm_num)
  refine ⟨2/δ,by positivity,?_⟩
  intro t far p q pr qr ph qh
  have tp:0<t:=(by positivity : 0<2/δ).trans_le far
  have less:t⁻¹<δ:=by
    rw [inv_lt_iff_one_lt_mul₀ tp];nlinarith only [(div_le_iff₀ dp).mp far,show δ*t=t*δ by ring]
  have nr(z:s.carrier)(zr:‖X z‖≤K*t):‖t⁻¹ • X z‖≤K:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr tp).le,←div_eq_inv_mul]
    exact (div_le_iff₀ tp).mpr zr
  have hi(z:s.carrier)(zh:t≤h z):1 ≤ inner ℝ (t⁻¹ • X z) m:=by
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (le_div_iff₀ tp).mpr (by simpa using zh)
  have eq:{w:s.carrier|(1/2:ℝ) < inner ℝ (t⁻¹ • X w) m}={w:s.carrier|t/2<h w}:=by
    ext w
    simp only [mem_ofPred_eq,real_inner_smul_left,←div_eq_inv_mul,lt_div_iff₀ tp]
    change (1/2)*t<h w ↔ t/2<h w
    ring_nf
  exact eq ▸ capture t⁻¹ ⟨inv_pos.mpr tp,less⟩ p q (nr p pr) (nr q qr) (hi p ph) (hi q qh)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_two_sufficiently_high_material_marks_within_one_fixed_multiple_of_the_same_positive_height_scale_of_an_unmarked_original_surface_join_above_half_that_height
