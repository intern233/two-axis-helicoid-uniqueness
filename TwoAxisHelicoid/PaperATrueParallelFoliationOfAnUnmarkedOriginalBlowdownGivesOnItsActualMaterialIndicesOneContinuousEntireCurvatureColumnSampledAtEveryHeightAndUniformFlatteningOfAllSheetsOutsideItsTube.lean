import TwoAxisHelicoid.PaperEveryUnmarkedOriginalBlowdownFoliatedByAllParallelTruePlanesHasOneGenuineEntireSingularCurveThroughTheOriginWithTheSameLipschitzBoundOnEveryScale
import TwoAxisHelicoid.PaperPhysicalApproximationUniformForCompactPlaneWindows
import TwoAxisHelicoid.PaperEveryCompactSpatialWindowMadeOfGenuineRegularFlatHeightsHasVanishingRescaledCurvatureForAllItsOriginalMaterial
import TwoAxisHelicoid.PaperParallelRegularBlowdownPlaquesControlAllMaterialNormalLinesOnEveryCompactSubsetOfTheirRegion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The high-curvature sample at every prescribed height is simultaneous over
the compact true column and exists on the entire original index tail. -/
theorem RawEndLimit.every_compact_part_of_the_true_singular_set_is_uniformly_sampled_by_actual_original_material_of_arbitrarily_high_rescaled_curvature
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){K:Set E3}(ck:IsCompact K)(within:K⊆D.P) (B:ℝ) {r:ℝ}(rp:0<r):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ i in atTop,∀x∈K,∃q:s.carrier,B*a i<surfaceCurvatureScale s.position q ∧ dist (a i • X q) x<r := by
  intro X
  let V:=fun i=>{q:s.carrier | B*a i<surfaceCurvatureScale s.position q}
  apply compact_window_of_material_point_approximation (fun i q=>a i • X q) V ck _ r rp
  intro x xk η hp
  filter_upwards [D.singular x (within xk) (ball x η) (ball_mem_nhds _ hp) B] with i ⟨q,xy,cv⟩
  have sc : surfaceCurvatureScale (fun q=>a i • s.position q) q=surfaceCurvatureScale s.position q/a i := by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (D.atlas.positive i) 0 q
  rw [sc] at cv
  exact ⟨q,(lt_div_iff₀ (D.atlas.positive i)).mp cv,xy⟩

/-- On the original material indices of a genuinely foliated blowdown:
uniformly hot samples fill its real column, while every original material
sheet outside a fixed tube is uniformly flat in curvature and Gauss line.
Only the choice of a compact window and positive resolution is required. -/
theorem RawEndLimit.the_same_genuine_entire_column_of_a_parallel_foliation_is_simultaneously_sampled_by_original_hot_points_at_all_bounded_heights_and_all_original_material_outside_its_tube_flattens
    {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3}
    (full:∀t:ℝ,IsFlatBlowdownPlane D.atlas m t) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N) :
    let X:=coordinateToEuclidean ∘ s.position
    let h:=fun x:E3=>inner ℝ x m
    ∃β:ℝ→E3,β 0=0 ∧ range β=D.P ∧ (∀t:ℝ,h (β t)=t) ∧ Continuous β ∧
      ∀R B:ℝ,∀ρ>0,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),
        (∀t∈Icc (-R) R,∃q:s.carrier,B*a i<surfaceCurvatureScale s.position q ∧ dist (a i • X q) (β t)<ρ) ∧
        (∀p:s.carrier,‖a i • X p‖≤R → ρ≤dist (a i • X p) (β (h (a i • X p))) →
          surfaceCurvatureScale s.position p<ε*a i ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)) := by
  intro X h
  obtain ⟨_,_,all⟩:=at_every_true_parallel_foliation_of_the_original_surface_one_genuine_entire_lipschitz_column_through_zero_is_exactly_the_singular_set_with_a_single_bound_for_all_scales s
  obtain ⟨β,zero,ran,sectionH,_,bc⟩:=all D full
  refine ⟨β,zero,ran,sectionH,bc,?_⟩
  intro R B ρ rp ε ep
  let K:=closedBall (0:E3) R ∩ {x:E3 | ρ≤dist x (β (h x))}
  have hc:Continuous h:=continuous_id.inner continuous_const
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.dist (bc.comp hc)))
  have missed (x:E3) (xk:x∈K) : x∉D.P := by
    rw [←ran]
    rintro ⟨t,rfl⟩
    have same:h (β t)=t:=sectionH t
    have wrong:=xk.2
    change ρ≤dist (β t) (β (h (β t))) at wrong
    rw [same,dist_self] at wrong
    exact rp.not_ge wrong
  have cv:=all_material_over_a_compact_family_of_regular_flat_heights_has_vanishing_rescaled_curvature D.atlas D.finer D.regular D.outside ck (m:=m) (fun x xk _=>⟨missed x xk,full _⟩) ep
  have nd:=uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques s normal D.finer D.atlas D.regular D.hits D.outside (n:=m) ck (by
    intro x xk xl
    have xr:x∈D.L \ D.P:=⟨xl,missed x xk⟩
    have f:=full (h x)
    exact ⟨xr,D.atlas.given_normal_eq_chart_sign xr f.1 (f.2.2.2 x xr rfl x (D.atlas.mem_leaf_self x))⟩) ep
  have hot:=D.every_compact_part_of_the_true_singular_set_is_uniformly_sampled_by_actual_original_material_of_arbitrarily_high_rescaled_curvature (K:=β '' Icc (-R) R) (isCompact_Icc.image bc) (by rw [←ran]; exact image_subset_range _ _) B rp
  filter_upwards [D.finer hot,cv,nd] with i ht cvi ndi
  refine ⟨fun t tr=>ht (β t) ⟨t,tr,rfl⟩,?_⟩
  intro p small far
  have k:a i • X p∈K:=⟨mem_closedBall_zero_iff.mpr small,far⟩
  exact ⟨cvi p k,ndi p k⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_compact_part_of_the_true_singular_set_is_uniformly_sampled_by_actual_original_material_of_arbitrarily_high_rescaled_curvature
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.the_same_genuine_entire_column_of_a_parallel_foliation_is_simultaneously_sampled_by_original_hot_points_at_all_bounded_heights_and_all_original_material_outside_its_tube_flattens
