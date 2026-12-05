import TwoAxisHelicoid.PaperOnEveryActualFiniteFixedFrameOriginalMaterialSpiralTheCanonicalHeightIsAnalyticLogMinimalAndTheSingleNormalizedDominantHorizontalCoordinateHasItsTrueHolomorphicGaussMapAndExactDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff ComplexConjugate

/-- Translate both logarithmic variables by the same fixed point on the true
rectangle.  The angular sign and the physical Cartesian slope are retained. -/
theorem a_translated_window_of_a_true_fixed_frame_original_rectangle_has_the_literal_normalized_dominant_coordinate_differential_used_by_the_gauss_stokes_estimate
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a R B ε:ℝ}(ap:0<a)(rp:1≤R)(bp:0≤B)(ep:0≤ε)(small:ε≤1/16)
    {m:E3}(unit:‖m‖=1)(F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))
    (project:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),
      concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (F (r,t))))=r.val • orientationRay (t.val:OrientationCircle))
    (tilt:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),let n:=N (coordinateToEuclidean (s.position (F (r,t))));‖n-m‖≤2*ε ∨ ‖n+m‖≤2*ε)(z₀:ℂ):
    let h:=originalFixedFrameLogHeight s F a m
    let p:=fun w=>materialCartesianSlopeOfLogHeight h 1 (w+z₀)
    let Q:=fun w=>exp (w+z₀)
    let G:=fun w=>conj (utsMgGauss (p w))
    ∃W:ℂ→ℂ,W 0=Q 0 ∧ ∀z:ℂ,z+z₀∈originalFixedFrameLogDomain R B →
      ContDiffAt ℝ 2 W z ∧ ‖p z‖≤4*ε ∧
      (∀v,fderiv ℝ W z v=v*Q z-horizontalGraphConjugateError (p z) (v*Q z)) ∧
      ∃A:ℂ→ℂ,AnalyticAt ℂ A (W z) ∧ G=ᶠ[𝓝 z] A ∘ W:=by
  intro h p Q G
  obtain ⟨V,at0,all⟩:=every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field
    s normal ap rp bp ep small unit F project tilt z₀ (exp z₀)
  let S:=fun w:ℂ=>w+z₀
  let W:=V ∘ S
  refine ⟨W,?_,?_⟩
  · simpa [W,S,Q] using at0
  intro z inside
  obtain ⟨_,_,_,size,_,smooth,der,A,hol,germ⟩:=all (z+z₀) inside
  have affine:ContDiff ℝ ∞ S:=contDiff_id.add contDiff_const
  have sd:HasFDerivAt S (ContinuousLinearMap.id ℝ ℂ) z:=(hasFDerivAt_id z).add_const z₀
  refine ⟨(smooth.of_le (by simp)).comp z (affine.of_le (by simp)).contDiffAt,size,?_,A,hol,?_⟩
  · intro v
    have df:=der.comp z sd
    change fderiv ℝ (V ∘ S) z v=_
    rw [df.fderiv]
    change dominantHorizontalGraphForm (p z) (fderiv ℝ exp (z+z₀) v)=_
    have de:fderiv ℝ exp (z+z₀) v=v*exp (z+z₀):=by rw [((hasDerivAt_exp (z+z₀)).hasFDerivAt.restrictScalars ℝ).fderiv];rfl
    rw [de,dominantHorizontalGraphForm_apply]
  · exact germ.comp_tendsto (affine.continuous.tendsto z)

theorem translating_the_actual_physical_log_projection_by_a_real_offset_and_a_whole_turn_is_exactly_the_rescaled_standard_projection
    {z₀:ℂ}{ρ:ℝ}(scale:exp z₀=(ρ:ℂ)) (z:ℂ):exp (z+z₀)=materialHorizontalLogProjection ρ z:=by
  rw [exp_add,scale];rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_translated_window_of_a_true_fixed_frame_original_rectangle_has_the_literal_normalized_dominant_coordinate_differential_used_by_the_gauss_stokes_estimate
#print axioms TwoAxisHelicoid.Paper.translating_the_actual_physical_log_projection_by_a_real_offset_and_a_whole_turn_is_exactly_the_rescaled_standard_projection
