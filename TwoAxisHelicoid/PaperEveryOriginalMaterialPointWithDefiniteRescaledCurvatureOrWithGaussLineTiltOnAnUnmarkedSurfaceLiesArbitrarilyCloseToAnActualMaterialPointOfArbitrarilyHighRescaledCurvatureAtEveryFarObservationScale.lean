import TwoAxisHelicoid.PaperEveryHeightOfTheTruePhysicalSupportOfAnArbitraryUnmarkedBlowdownIsAnActualEntireFlatPlane
import TwoAxisHelicoid.PaperInEveryActualUnmarkedOriginalBlowdownAllMaterialApproachingTheHeightOfAnyGenuineSingularityAtADifferentSpatialPointHasVanishingRescaledCurvatureAndACommonGaussLine
import TwoAxisHelicoid.PaperATrueParallelFoliationOfAnUnmarkedOriginalBlowdownGivesOnItsActualMaterialIndicesOneContinuousEntireCurvatureColumnSampledAtEveryHeightAndUniformFlatteningOfAllSheetsOutsideItsTube

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Every original material point outside the prescribed neighborhoods of
actual arbitrarily hot centers has arbitrarily small rescaled curvature and
normal-line tilt in the sampled central frame. Only heights actually reached
by the physical support are used. -/
theorem in_every_bounded_observation_window_at_all_large_scales_on_an_unmarked_original_surface_each_material_point_either_flattens_or_is_arbitrarily_close_to_a_genuinely_hot_material_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    (R B:ℝ){ρ ε:ℝ}(rp:0<ρ)(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,‖a • X p‖≤R →
      (surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε)) ∨
      ∃q:s.carrier,B*a<surfaceCurvatureScale s.position q ∧ dist (a • X p) (a • X q)<ρ := by
  intro X
  let good:=fun a (p:s.carrier)=>(surfaceCurvatureScale s.position p<ε*a ∧ (‖N (X p)-u a‖<ε ∨ ‖N (X p)+u a‖<ε)) ∨ ∃q:s.carrier,B*a<surfaceCurvatureScale s.position q ∧ dist (a • X p) (a • X q)<ρ
  change ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,‖a • X p‖≤R → good a p
  by_contra! bad
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i := by dsimp [e];positivity
  choose a ab p pR fail using fun i:ℕ=>bad (e i) (ep' i)
  have ap(i:ℕ):0<a i := (ab i).1
  have ez:Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sh:Tendsto a atTop (𝓝 0) := squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a ap sh
  let v:=fun i=>u (a (f i))
  let Y:=fun i (z:s.carrier)=>a (f i) • X z
  let P:=fun i=>Y i (p (f i))
  have cv : ∀ᶠ i in (D.l:Filter ℕ),v i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (u (a (f i))) 0=1;rw [dist_zero_right,choice.1])
  have cp : ∀ᶠ i in (D.l:Filter ℕ),P i∈closedBall (0:E3) R := .of_forall (fun i=>mem_closedBall_zero_iff.mpr (pR (f i)))
  obtain ⟨m,_,mlim⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v) cv
  obtain ⟨x,_,xlim⟩:=(isCompact_closedBall (0:E3) R).ultrafilter_le_nhds' (D.l.map P) cp
  have mc:Tendsto v (D.l:Filter ℕ) (𝓝 m):=mlim
  have xc:Tendsto P (D.l:Filter ℕ) (𝓝 x):=xlim
  by_cases sing:x∈D.P
  · have hs:∀ᶠ i in (D.l:Filter ℕ),∀z∈({x}:Set E3),∃q:s.carrier,B*a (f i)<surfaceCurvatureScale s.position q ∧ dist (Y i q) z<ρ/2 := D.finer (D.every_compact_part_of_the_true_singular_set_is_uniformly_sampled_by_actual_original_material_of_arbitrarily_high_rescaled_curvature (K:={x}) isCompact_singleton (singleton_subset_iff.mpr sing) B (half_pos rp))
    obtain ⟨i,hit,near⟩:=(hs.and (Metric.tendsto_nhds.mp xc (ρ/2) (half_pos rp))).exists
    obtain ⟨q,hot,close⟩:=hit x (mem_singleton _)
    apply fail (f i) (Or.inr ⟨q,hot,?_⟩)
    change dist (P i) (Y i q)<ρ
    have e:dist (Y i q) x<ρ/2:=close
    rw [dist_comm] at e
    exact (dist_triangle (P i) x (Y i q)).trans_lt (by linarith)
  have xl:x∈D.L:=by
    by_contra miss
    obtain ⟨V,nv,off⟩:=D.outside x miss
    have vin:∀ᶠ i in (D.l:Filter ℕ),P i∈V:=xc nv
    obtain ⟨i,pi,lost⟩:=(vin.and (D.finer off)).exists
    exact lost (p (f i)) pi
  have central:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice mc
  have plane:=D.on_every_genuine_blowdown_of_an_unmarked_original_surface_every_height_attained_by_the_physical_support_carries_an_entire_affine_flat_plane central x xl
  obtain ⟨_,_,_,_,_,_,_,onlyOne⟩:=D.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core central
  obtain ⟨y,ys,yh⟩:=(onlyOne _ plane).exists
  have sep:x≠y:=fun eq=>sing (eq.symm ▸ ys)
  have all:=D.all_actual_material_approaching_a_different_spatial_point_at_the_height_of_a_true_singularity_flattens_in_curvature_and_in_its_moving_gauss_line normal choice mc (p ∘ f) xc ys sep yh.symm ep
  obtain ⟨i,works⟩:=all.exists
  exact fail (f i) (Or.inl works)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_bounded_observation_window_at_all_large_scales_on_an_unmarked_original_surface_each_material_point_either_flattens_or_is_arbitrarily_close_to_a_genuinely_hot_material_point
