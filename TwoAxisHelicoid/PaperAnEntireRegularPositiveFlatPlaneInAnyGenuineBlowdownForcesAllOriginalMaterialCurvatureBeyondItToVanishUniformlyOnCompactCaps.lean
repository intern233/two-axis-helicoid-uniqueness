import TwoAxisHelicoid.PaperAContinuousTransversePhysicalSectionSeparatesTheTwoSidesForEveryActualMaterialPathWhoseHorizontalProjectionRemainsInItsDisk
import TwoAxisHelicoid.PaperEachCompactDiskOfAnyCompletelyRegularFlatPlaneOfAnArbitraryUnmarkedRawAtlasHasUniformTrueOriginalTransverseSections
import TwoAxisHelicoid.PaperOriginalHighCurvaturePathToCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology unitInterval RealInnerProductSpace
/-- Every bounded cap strictly beyond any positive regular full flat plane
has uniformly vanishing rescaled curvature on all material sheets. A
high-curvature mark would be connected inside a fixed ball to the compact
core, crossing a genuine transverse original graph over this entire ball. -/
theorem an_entire_regular_positive_flat_plane_of_any_genuine_raw_blowdown_forces_vanishing_curvature_of_all_material_beyond_the_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)
    (core:s.carrier)(cp:0<c)(plane:∀v:E3,inner ℝ v m=c→v∉S)
    (T δ η:ℝ)(tp:0<T)(dp:0<δ)(ep:0<η):
    ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,‖a i • coordinateToEuclidean (s.position q)‖<T→
      c+δ≤ inner ℝ (a i • coordinateToEuclidean (s.position q)) m→surfaceCurvatureScale s.position q<η*a i:=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨ε,C,ee,cc,raw⟩:=original_high_curvature_marks_join_core_inside_ball
  obtain ⟨B,bp,paths⟩:=raw s core
  let R:=max (T/ε) (C/η)+1
  have ta:T/ε<R:=lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have tc:C/η<R:=lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have rp:0<R:=(div_pos tp ee).trans ta
  let d:=min (c/2) (δ/2)
  have hp:0<d:=lt_min (half_pos cp) (half_pos dp)
  have u0:0<c-d:=by dsimp [d];linarith only [min_le_left (c/2) (δ/2),cp]
  have u1:d≤δ:=(min_le_right _ _).trans (by linarith)
  have initial:Tendsto (fun i=>inner ℝ (a i • X core) m) atTop (𝓝 0):=by
    simpa only [zero_smul,inner_zero_left] using (sh.smul_const (X core)).inner (tendsto_const_nhds (x:=m))
  have regdisk(z:ℂ)(_:‖z‖≤R):c • m+concentrationPlaneInclusion flat.1 z∉S:=by
    apply plane
    have orth:inner ℝ (concentrationPlaneInclusion flat.1 z) m=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 z).property
    rw [inner_add_left,orth,add_zero,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
  have sec:=each_regular_flat_disk_of_any_raw_atlas_has_an_actual_original_transverse_section_with_uniform_height_error s fine A regular hits off normal flat rp regdisk hp
  filter_upwards [sec,fine (initial.eventually_lt_const u0),fine (sh.eventually_lt_const (div_pos rp bp))] with i graph init small
  intro q inside upper
  by_contra! big
  have aPos:=A.positive i
  have B0:B≤R/a i:=by
    apply (le_div_iff₀ aPos).mpr
    simpa only [mul_comm] using ((lt_div_iff₀ bp).mp small).le
  have near:‖X q‖<ε*(R/a i):=by
    rw [←mul_div_assoc,lt_div_iff₀ aPos,mul_comm ‖X q‖]
    rw [norm_smul,Real.norm_of_nonneg aPos.le] at inside
    exact inside.trans (by linarith only [(div_lt_iff₀ ee).mp ta])
  have blow:C/(R/a i)<surfaceCurvatureScale s.position q:=by
    calc C/(R/a i)=C/R*a i:=by field_simp
         _<η*a i:=mul_lt_mul_of_pos_right ((div_lt_iff₀ rp).mpr (by linarith only [(div_lt_iff₀ ep).mp tc])) aPos
         _≤_:=big
  obtain ⟨γ,stays⟩:=paths (R/a i) B0 q near blow
  obtain ⟨F,sectionData⟩:=graph
  apply a_true_transverse_material_graph_forbids_every_path_crossing_between_its_two_height_sides_inside_its_projection_disk s normal flat.1 aPos F (fun z=>(sectionData z).1) (fun z=>(sectionData z).2.1) (s0:=c-d) (s1:=c+d) _ γ init.le (by linarith only [u1,upper])
  · intro t
    apply ((concentrationPlaneProjection_properties flat.1).2.2.1 _).trans
    rw [norm_smul,Real.norm_of_nonneg aPos.le,mul_comm]
    exact ((lt_div_iff₀ aPos).mp (stays t)).le
  · intro z
    have hh:=abs_lt.mp (sectionData z).2.2
    simp only [Function.comp_apply] at hh
    constructor <;> linarith [hh.1,hh.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_regular_positive_flat_plane_of_any_genuine_raw_blowdown_forces_vanishing_curvature_of_all_material_beyond_the_plane
