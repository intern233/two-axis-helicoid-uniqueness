import TwoAxisHelicoid.PaperAnyUnmarkedOriginalEndOmittingOneFixedNorthPolarCapHasAProperHorizontalMinusPrimitiveAndConformalFilling
import TwoAxisHelicoid.PaperEveryProperRotationCarriesTheOriginalInducedAtlasAndPrescribedUnitNormalWithoutAssumingAnyFilling
import TwoAxisHelicoid.PaperTheActualNormalsOfEveryUnmarkedFilledMinimalPuncturedTorusAccumulateOnTheEntireUnitSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- On the unmarked original surface the normal approaches its positive
vertical pole cofinally, without a conformal assumption on its end. -/
theorem every_unmarked_original_punctured_torus_approaches_the_positive_vertical_normal_at_infinity
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (c:ℝ) (cp:c<1):
    ∃ᶠ p:M in cocompact M,c<(N (p:E3)) 2 := by
  let _:=S
  let _:=hS.1
  intro missing
  have cap:∀ᶠ p:M in cocompact M,(N (p:E3)) 2≤c:=missing.mono fun _ h=>le_of_not_gt h
  obtain ⟨_,_,_,_,E,he,_,_⟩:=one_missing_north_normal_cap_forces_a_proper_original_horizontal_minus_primitive_and_filling raw normal hS c cp cap
  have freq:=the_true_north_normal_is_approached_on_each_unmarked_filled_end raw normal hS E he c cp
  exact freq (E.from_zero.eventually missing)

/-- Every point of the unit sphere is approached arbitrarily closely by
the true normal at infinity of every unmarked original properly embedded
minimal punctured torus. No filling or distinguished axis is assumed. -/
theorem the_unconditional_cluster_set_of_true_normals_at_infinity_of_any_unmarked_original_minimal_punctured_torus_is_the_entire_sphere
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (n:E3) (unit:‖n‖=1) (ε:ℝ) (ep:0<ε):
    ∃ᶠ p:M in cocompact M,dist (N (p:E3)) n<ε := by
  let _:=S
  let _:=hS.1
  obtain ⟨R,proper,align⟩:=paper_proper_rotation_with_prescribed_physical_height_axis n unit
  obtain ⟨rawP,normalP,T,hT,_⟩:=a_proper_rotation_transports_an_unmarked_original_induced_atlas_and_normal_without_any_end_hypothesis raw normal hS R proper
  let _:=T
  let _:=hT.1
  let j:M≃ₜ(R '' M):=R.toHomeomorph.image M
  have hit:=every_unmarked_original_punctured_torus_approaches_the_positive_vertical_normal_at_infinity rawP normalP hT (1-ε^2/2) (by nlinarith [sq_pos_of_pos ep])
  intro missing
  have never:(∀ᶠ q:R '' M in cocompact _,¬dist (N (j.symm q:E3)) n<ε):=j.symm.isClosedEmbedding.tendsto_cocompact.eventually missing
  obtain ⟨q,high,bad⟩:=(hit.and_eventually never).exists
  let F:=N (j.symm q:E3)
  change 1-ε^2/2<(R F) 2 at high
  have ip:(R F) 2=inner ℝ F n:=by rw [←align,←R.inner_map_map,R.apply_symm_apply,inner_e3]
  rw [ip] at high
  apply bad
  change dist F n<ε
  rw [dist_eq_norm]
  have nn:‖F‖=1:=normal.unit _ (j.symm q).property
  have sq:=norm_sub_sq_real F n
  rw [unit,nn] at sq
  nlinarith [norm_nonneg (F-n)]

/-- The cofinal spherical conclusion as a direct witness on the original
carrier beyond any requested physical radius. -/
theorem arbitrarily_far_material_normals_of_every_unmarked_original_minimal_punctured_torus_approach_every_prescribed_unit_vector
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (n:E3) (unit:‖n‖=1) (R ε:ℝ) (ep:0<ε):
    ∃ p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖ ∧ dist (N (coordinateToEuclidean (s.position p))) n<ε := by
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have compact:=cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) R)
  have freq:=the_unconditional_cluster_set_of_true_normals_at_infinity_of_any_unmarked_original_minimal_punctured_torus_is_the_entire_sphere ⟨s,hs⟩ normal hS n unit ε ep
  obtain ⟨q,near,out⟩:=(freq.and_eventually compact.compl_mem_cocompact).exists
  have far:R<‖(q:E3)‖:=lt_of_not_ge fun h=>out (mem_closedBall_zero_iff.mpr h)
  have member:(q:E3)∈s.image:=hs.symm ▸ q.property
  obtain ⟨p,hp⟩:=member
  change coordinateToEuclidean (s.position p)=(q:E3) at hp
  exact ⟨p,by rw [hp];exact far,by rw [hp];exact near⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_punctured_torus_approaches_the_positive_vertical_normal_at_infinity
#print axioms TwoAxisHelicoid.Paper.the_unconditional_cluster_set_of_true_normals_at_infinity_of_any_unmarked_original_minimal_punctured_torus_is_the_entire_sphere
#print axioms TwoAxisHelicoid.Paper.arbitrarily_far_material_normals_of_every_unmarked_original_minimal_punctured_torus_approach_every_prescribed_unit_vector
