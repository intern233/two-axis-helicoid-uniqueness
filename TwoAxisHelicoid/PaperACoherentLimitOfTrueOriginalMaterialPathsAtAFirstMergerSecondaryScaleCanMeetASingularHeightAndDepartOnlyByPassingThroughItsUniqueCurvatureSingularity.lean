import TwoAxisHelicoid.PaperInAnyConnectedUniformLimitOfTrueMaterialPathsLocalComponentTrappingAtAFlatHeightForcesTheWholeLimitPathToHaveThatHeight
import TwoAxisHelicoid.PaperEachActualSecondaryCurvatureSingularityAtANonzeroFirstMergerFlatLevelCarriesGenuineHorizontalLimitDisksAtEveryPointOfItsPuncturedPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem at_every_regular_flat_germ_of_a_genuine_secondary_zoom_the_whole_fixed_radius_component_through_any_converging_material_mark_has_vanishing_height
    (s:PaperSurface)(q p:ℕ→s.carrier)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(ap:∀i,0<a i)(tp:∀i,0<t i):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (q i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    ∀{x n:E3}{h:ℝ},x∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ) →
    Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 x) →HasCenteredOriginalFlatGerm s q b l n h x →
    ∃ρ>0,∀ε>0,∀ᶠ i in (l:Filter ℕ),∀v∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (p i)) ρ) (p i),
      |inner ℝ n (Z i v)-h|<ε := by
  intro o b Y Z x n h regular hit seed
  obtain ⟨U,op,cover,B,_,bounds⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=x)) (fun z hz=>by rw [mem_singleton_iff.mp hz];exact regular)
  obtain ⟨R,rp,ballU⟩:=Metric.isOpen_iff.mp op x (cover (mem_singleton x))
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  apply a_true_flat_germ_at_a_regular_translated_mark_traps_its_entire_original_ball_component_at_vanishing_height_on_one_fixed_radius s q p b l bp (B:=B) (half_pos rp) seed hit
  filter_upwards [bounds,Metric.tendsto_nhds.mp hit (R/2) (half_pos rp)] with i bd near
  intro z close
  have phys:Z i z=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position z)-o i):=by
    dsimp only [Z,Function.comp_apply,Y,centeredCurvatureDilation,b,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have zx:dist (Z i z) x<R:=(dist_triangle _ _ _).trans_lt (by linarith only [near,close])
  have hb:=bd z (ballU (mem_ball.mpr (phys ▸ zx)))
  change t i*surfaceCurvatureScale (fun z=>a i • s.position z) z≤B at hb
  rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) z (bp i)]
  have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 z
  simp only [sub_zero] at scale
  rw [scale] at hb
  convert hb using 1
  dsimp only [b];field_simp

/-- In the limit of original paths a genuine secondary singular level can
be entered or left only through its unique exceptional spatial point. -/
theorem every_connected_uniform_limit_of_original_paths_at_a_first_merger_zoom_that_meets_and_leaves_a_singular_height_contains_that_exact_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (q:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    {J:Type*}[TopologicalSpace J][LocallyConnectedSpace J][PreconnectedSpace J](γ:ℕ→C(J,s.carrier))(g:C(J,E3)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (q i))
    let b:=fun i=>a i/t i
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun x:E3=>inner ℝ n x
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→TendstoUniformly (fun i=>Z i ∘ γ i) g (D.l:Filter ℕ) →
    ∀z∈S,∀u v:J,H (g u)=H z→H (g v)≠H z→z∈range g := by
  classical
  intro o b Z S H ow cv z zs u v contact leaves
  by_contra miss
  apply leaves
  apply local_original_component_trapping_preserves_one_height_along_a_connected_uniform_limit_of_true_material_maps Z γ D.l g cv H (continuous_const.inner continuous_id) (H z) _ contact
  intro j eq
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have uniq:=(graph D nz wh flat normal (Eventually.of_forall tp) tz ow).2.2.1
  have different:g j≠z:=fun same=>miss ⟨j,same⟩
  have reg:g j∉S:=fun ss=>different (uniq ss zs (by simpa only [H,real_inner_comm n] using eq))
  have seed:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal q tp tz ow z zs (g j) eq different
  exact at_every_regular_flat_germ_of_a_genuine_secondary_zoom_the_whole_fixed_radius_component_through_any_converging_material_mark_has_vanishing_height s q (fun i=>γ i j) D.l a t D.marks.positive tp reg (cv.tendsto_at j) seed

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_connected_uniform_limit_of_original_paths_at_a_first_merger_zoom_that_meets_and_leaves_a_singular_height_contains_that_exact_singularity
