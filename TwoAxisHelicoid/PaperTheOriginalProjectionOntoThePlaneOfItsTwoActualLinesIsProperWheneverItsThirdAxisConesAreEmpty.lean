import TwoAxisHelicoid.PaperAUniformFlatCentralNormalAlongTheCommonPerpendicularForcesTheTrueSurfaceToAvoidTwoFixedOutgoingCones
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- Orthogonal projection of the physical original surface onto the
plane spanned by its two actual lines, in the standard complex coordinate. -/
def physicalTwoAxisPlaneProjection (s:PaperSurface) (p:s.carrier):ℂ:=
  ⟨s.position p 0,s.position p 2⟩

theorem the_norm_of_the_true_two_axis_projection_is_the_distance_to_the_common_perpendicular
    (s:PaperSurface)(p:s.carrier):
    dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,s.position p 1,0])=‖physicalTwoAxisPlaneProjection s p‖:=by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_three]
  simp [coordinateToEuclidean,physicalTwoAxisPlaneProjection,Real.norm_eq_abs,pow_two]

/-- Two genuine empty cones around the common perpendicular give a quantitative
bound for its transverse height and properness of the orthogonal projection
of the full unscaled original surface. -/
theorem empty_third_axis_cones_give_properness_of_the_full_two_axis_projection
    (s:PaperSurface){δ R:ℝ}(dp:0<δ)(rp:0<R)
    (cones:∀t:ℝ,R≤|t|→∀p:s.carrier,δ*|t|≤dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0])):
    (∀p:s.carrier,|s.position p 1| ≤ max R (‖physicalTwoAxisPlaneProjection s p‖/δ)) ∧
    IsProperMap (physicalTwoAxisPlaneProjection s):=by
  have bound(p:s.carrier):|s.position p 1| ≤ max R (‖physicalTwoAxisPlaneProjection s p‖/δ):=by
    by_cases small:|s.position p 1| ≤ R
    · exact small.trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ dp).mpr
      rw [mul_comm,←the_norm_of_the_true_two_axis_projection_is_the_distance_to_the_common_perpendicular]
      exact cones _ (le_of_not_ge small) p
  let P:=physicalTwoAxisPlaneProjection s
  have cP:Continuous P:=by
    change Continuous (fun p:s.carrier=>Complex.mk (s.position p 0) (s.position p 2))
    exact Complex.equivRealProdCLM.symm.continuous.comp (((continuous_apply 0).comp s.closedEmbedding.continuous).prodMk ((continuous_apply 2).comp s.closedEmbedding.continuous))
  refine ⟨bound,isProperMap_iff_isCompact_preimage.mpr ⟨cP,?_⟩⟩
  · intro K compact
    obtain ⟨C,inB⟩:=compact.isBounded.subset_closedBall (0:ℂ)
    let B:=max C (max R (C/δ))
    have bp:0≤B:=rp.le.trans <| (le_max_left R (C/δ)).trans (le_max_right _ _)
    have big:=s.closedEmbedding.isProperMap.isCompact_preimage (isCompact_closedBall (0:Fin 3→ℝ) B)
    apply big.of_isClosed_subset (compact.isClosed.preimage cP)
    intro q hq
    have cap:‖P q‖≤C:=mem_closedBall_zero_iff.mp (inB hq)
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg bp).mpr
    intro j
    fin_cases j
    · exact ((Complex.abs_re_le_norm (P q)).trans cap).trans (le_max_left _ _)
    · exact ((bound q).trans (max_le_max_left R (div_le_div_of_nonneg_right cap dp.le))).trans (le_max_right _ _)
    · exact ((Complex.abs_im_le_norm (P q)).trans cap).trans (le_max_left _ _)

/-- In the persistent third-axis-normal branch of the original two-axis
dichotomy, the two physical Cartesian heights jointly give a proper map. -/
theorem a_persistent_flat_third_axis_normal_forces_the_original_two_axis_projection_to_be_proper
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (every:∀{a:ℕ→ℝ}{l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) (_sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (_blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (_reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (_hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (_outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V), ∃c:ℝ,IsFlatBlowdownPlane A e2 c):
    IsProperMap (physicalTwoAxisPlaneProjection s):=by
  obtain ⟨δ,dp,R,rp,cones⟩:=a_persistent_flat_third_axis_normal_excludes_two_fixed_outgoing_cones_from_the_original_surface
    s horizontal vertical every
  exact (empty_third_axis_cones_give_properness_of_the_full_two_axis_projection s dp rp cones).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_norm_of_the_true_two_axis_projection_is_the_distance_to_the_common_perpendicular
#print axioms TwoAxisHelicoid.Paper.empty_third_axis_cones_give_properness_of_the_full_two_axis_projection
#print axioms TwoAxisHelicoid.Paper.a_persistent_flat_third_axis_normal_forces_the_original_two_axis_projection_to_be_proper
