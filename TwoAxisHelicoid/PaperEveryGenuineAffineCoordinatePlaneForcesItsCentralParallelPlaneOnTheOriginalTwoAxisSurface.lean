import TwoAxisHelicoid.PaperOriginalUnboundedAreaRatiosForceDivergentAreaOnEveryDistantShellAndPhysicalConcentrationOnEverySphere
import TwoAxisHelicoid.PaperGenuineAxialCentralPlanesSeparateEveryMaterialConcentrationAndEveryDoubleLeafIntoTheirActualSingularLevels
import TwoAxisHelicoid.PaperEveryBlowdownOfTheActualTwoAxisSurfaceHasAnAffineFlatCoordinatePlaneWithoutEndAssumptions
import TwoAxisHelicoid.PaperPlaneHasPointAwayFromRawSingularities
import TwoAxisHelicoid.TwoAxisSlabExteriorAndFlatClosure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every affine flat plane of a two-axis blowdown has its parallel plane
through the origin in the same atlas. The concentrating points are supplied
by the area at all small spheres of the original surface. -/
theorem the_area_of_the_original_two_axis_surface_forces_the_central_level_of_every_genuine_flat_plane
    (s:PaperSurface)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)

    {m:E3}{c:ℝ}(seed:IsFlatBlowdownPlane A m c):IsFlatBlowdownPlane A m 0:=by
  obtain ⟨N,nc,nu,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  have spheres:=genuine_two_axis_blowdowns_have_physical_area_concentration_on_every_sphere s horizontal vertical
    A.positive l (shrinks.mono_left finer)
  let r:=fun i:ℕ=>1/((i:ℝ)+1)
  have rp(i:ℕ):0<r i:=by dsimp [r];positivity
  choose x rad conc using fun i:ℕ=>spheres (r i) (rp i)
  let h:=fun i=>inner ℝ (x i) m
  have ht:Tendsto h atTop (𝓝 0):=by
    have rv:Tendsto r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have xc:Tendsto x atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [rad] using rv)
    simpa only [inner_zero_left] using xc.inner (tendsto_const_nhds (x:=m))
  have levels(i:ℕ):IsFlatBlowdownPlane A m (h i):=by
    by_cases si:x i∈S
    · exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer shrinks A blowup regular hits outside A.closedL seed _ si
        (fun eq=>by have x0:=rad i;rw [eq,norm_zero] at x0;exact (rp i).ne x0)
    · have live:x i∈L\S:=⟨actual_concentration_point_mem_limit finer outside (conc i),si⟩
      exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer shrinks A blowup regular hits outside nc nu orth seed
        (A.concentration_regular_implies_double_sheets nc nu orth finer regular hits live (conc i))
  have dim:dimH S≤1:=(raw_blowdown_singular_projection_cover s a shrinks finer A blowup regular hits outside).1
  obtain ⟨y,hy,ys⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim seed.1 0
  have yp:inner ℝ y m=0:=(real_inner_comm _ _).trans hy
  by_cases zero:∃i,h i=0
  · obtain ⟨i,hi⟩:=zero
    exact hi ▸ levels i
  by_cases pos:∃ᶠ i in atTop,0<h i
  · choose j ge good using frequently_atTop.mp pos
    exact isFlatBlowdownPlane_of_tendsto_gt A seed.1 good (ht.comp (tendsto_atTop_mono ge tendsto_id)) (fun i=>levels (j i)) yp ys
  · have neg:∀ᶠ i in atTop,h i<0:=by
      filter_upwards [not_frequently.mp pos] with i le
      exact lt_of_le_of_ne (le_of_not_gt le) (fun e=>zero ⟨i,e⟩)
    choose j ge good using frequently_atTop.mp neg.frequently
    exact isFlatBlowdownPlane_of_tendsto_lt A seed.1 good (ht.comp (tendsto_atTop_mono ge tendsto_id)) (fun i=>levels (j i)) yp ys
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_area_of_the_original_two_axis_surface_forces_the_central_level_of_every_genuine_flat_plane
