import TwoAxisHelicoid.PaperAPlanarGermAtAnyHeightSeparatedFromAGenuinePuncturedFlatLevelByAnOtherwiseEntirelyRegularBandMustHaveTheSameNormalAsThatLevel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- For a closed set of singular heights, every regular planar germ can
be followed to the closest singular height. Only one singular point at
each height and regularity away from the true singular set are used. -/
theorem each_planar_germ_at_a_regular_point_has_the_common_unoriented_normal_when_every_singular_height_carries_its_actual_punctured_plane
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(bp:∀i,0<b i)
    {n:E3}(nu:‖n‖=1)(S:Set E3)(ne:S.Nonempty) :
    let H:=fun v:E3=>inner ℝ n v
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    IsClosed (H '' S)→InjOn H S→
    (∀y∉S,∃r>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (Y i p)) y<r → surfaceCurvatureScale (Y i) p≤B) →
    (∀o∈S,∀y:E3,y≠o→H y=H o→HasCenteredOriginalFlatGerm s q b l n (H o) y) →
    ∀{x m:E3},x∉S→‖m‖=1→HasCenteredOriginalFlatGerm s q b l m (inner ℝ m x) x→n=m ∨ n= -m := by
  intro H Y closed inj regular levels x m clear mu seed
  obtain ⟨t,⟨o,os,rfl⟩,nearest⟩:=closed.exists_infDist_eq_dist (ne.image H) (H x)
  by_cases already:H x=H o
  · have different:x≠o:=fun eq=>clear (eq ▸ os)
    exact two_genuine_flat_germs_on_the_same_translated_original_sequence_meeting_at_one_point_have_parallel_unit_normals bp mu nu seed (levels o os x different already)
  apply every_actual_flat_germ_across_a_regular_band_from_an_entire_punctured_flat_level_has_that_levels_unoriented_normal s q b l bp mu nu x o already _ (levels o os) seed
  intro y between away
  apply regular
  intro ys
  have small:dist (H x) (H o) ≤ dist (H x) (H y):=nearest ▸ infDist_le_dist_of_mem (mem_image_of_mem H ys)
  have atO:H y=H o:=by
    rcases le_total (H x) (H o) with up|down
    · rw [uIcc_of_le up] at between
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr up),abs_of_nonpos (sub_nonpos.mpr between.1)] at small
      linarith only [small,between.2]
    · rw [uIcc_of_ge down] at between
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr down),abs_of_nonneg (sub_nonneg.mpr between.2)] at small
      linarith only [small,between.1]
  exact away atO (inj ys os atO)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_planar_germ_at_a_regular_point_has_the_common_unoriented_normal_when_every_singular_height_carries_its_actual_punctured_plane
