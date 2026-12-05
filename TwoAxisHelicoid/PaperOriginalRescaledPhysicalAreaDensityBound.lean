import TwoAxisHelicoid.PaperHarmonicChartAreaRatioComparison
import TwoAxisHelicoid.PaperScaledCollarConformalPair
import TwoAxisHelicoid.PaperRawPhysicalCollarHarmonicity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Metric Laplacian
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace

/-- A bounded area of a fixed outer physical ball bounds the area ratio of
every smaller ball with that center, uniformly for late original scales.
Only a compact complement of the genuine holomorphic chart is needed. -/
theorem original_rescaled_physical_area_ratio_bound_in_end_chart
    (s:PaperSurface) {M:Set E3} (hs:s.image=M)
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)
    (a:ℕ→ℝ) {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    (p:E3) {R:ℝ} (Rp:0<R) (away:2*R<‖p‖) :
    ∃B:ℝ,0≤B ∧ ∀ᶠ i in l,∀r k:ℝ,0<r → r≤R → 0≤k →
      s.rescaledPhysicalArea a i (closedBall p (2*R))≤ENNReal.ofReal k →
        s.rescaledPhysicalArea a i (ball p r)≤ENNReal.ofReal (B*k*r^2) := by
  have embedded:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=embedded.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨_,_,_,sy,_,_,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d hd
  have yh:=original_holomorphic_parameter_has_harmonic_physical_position ⟨s,hs⟩ normal hS d hd
  have closed:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  obtain ⟨b,bp,bd⟩:=((core.image (continuous_subtype_val:Continuous (Subtype.val:M→E3))).isBounded).exists_pos_norm_le
  obtain ⟨B,Bp,comparison⟩:=harmonic_chart_area_ratio_comparison p Rp
  refine ⟨B,Bp,?_⟩
  filter_upwards [shr.eventually_lt_const (div_pos (sub_pos.mpr away) bp)] with i small
  let Z:=fun q:M=>a i • (q:E3)
  let X:=Z ∘ d.symm
  let hom:E3≃ₜE3:=
    {toFun:=fun v=>a i • v
     invFun:=fun v=>(a i)⁻¹ • v
     left_inv:=inv_smul_smul₀ (pos i).ne'
     right_inv:=smul_inv_smul₀ (pos i).ne'
     continuous_toFun:=continuous_id.const_smul (a i)
     continuous_invFun:=continuous_id.const_smul ((a i)⁻¹)}
  have proper:IsProperMap Z:=hom.isProperMap.comp closed.isClosedEmbedding_subtypeVal.isProperMap
  have inside:Z ⁻¹' closedBall p (2*R)⊆d.source:=by
    intro q hq
    by_contra out
    have bq:=bd q.val ⟨q,out,rfl⟩
    have nq:‖Z q‖<‖p‖-2*R:=by
      change ‖a i • (q:E3)‖<_
      rw [norm_smul,Real.norm_of_nonneg (pos i).le]
      exact (mul_le_mul_of_nonneg_left bq (pos i).le).trans_lt ((lt_div_iff₀ bp).mp small)
    have tri:=dist_triangle p (Z q) 0
    rw [dist_zero_right,dist_zero_right,dist_comm p] at tri
    have clos:dist (Z q) p≤2*R:=hq
    linarith
  have har(z:ℂ)(hz:z∈d.target):HarmonicAt X z:=(yh z hz).const_smul (c:=a i)
  have compare:=comparison d Z proper (sy.const_smul (a i)) (fun z hz=>(har z hz).2.self_of_nhds) inside
    (scaled_original_collar_tangent_pair s hs j jp normal hS d hd (a i))
  have identity (U:Set E3) (me:MeasurableSet U) (sub:U⊆closedBall p (2*R)):
      s.rescaledPhysicalArea a i U=
      ∫⁻z in {z:ℂ|(z∈d.target ∧ z∈(univ:Set ℂ)) ∧ X z∈U},ENNReal.ofReal (‖fderiv ℝ X z 1‖^2):=by
    apply Eq.trans _ (actual_marked_rescaled_area_eq_ideal_parameter_energy s hs j jp normal hS d hd a i (pos i) MeasurableSet.univ me)
    unfold PaperSurface.rescaledPhysicalArea PaperSurface.rescaledAreaFrom
    congr 2
    symm
    apply inter_eq_right.mpr
    intro q hq
    exact ⟨inside (show Z (j q)∈closedBall p (2*R) from sub hq),mem_univ _⟩
  intro r k rp rR kp mass
  have sub:ball p r⊆closedBall p (2*R):=ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [identity _ isClosed_closedBall.measurableSet (Subset.rfl)] at mass
  rw [identity _ isOpen_ball.measurableSet sub]
  exact compare r k rp rR kp mass
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_rescaled_physical_area_ratio_bound_in_end_chart
