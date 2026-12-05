import TwoAxisHelicoid.PaperLogRectanglePhysicalVolume
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
/-- No integer turn cutoff is needed; the open parameter region may have angular width varying with radius. The measured area belongs to the original surface, with its actual physical multiplicity. -/
theorem an_injected_smooth_logarithmic_patch_on_any_open_domain_of_an_original_surface_has_true_rescaled_area_at_least_its_lebesgue_area_times_the_squared_inner_radius
    {s:PaperSurface} {a:ℝ}(ap:0<a){p:s.carrier}{T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    {φ:ℂ→s.carrier}{u:ℂ→ℝ}{U:Set ℂ}(op:IsOpen U)(inj:InjOn φ U)
    (smoothU:∀z∈U,ContDiffAt ℝ ∞ u z)(orthogonal:∀v w,T v ⬝ᵥ T w=v ⬝ᵥ w)
    (graph:∀z∈U,T (a • s.position (φ z)-a • s.position p)=logarithmicGraph u z)
    {c:ℝ}(cp:0<c)(rad:∀z∈U,c≤Real.exp z.re):
    ENNReal.ofReal (c^2)*volume U≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea (φ '' U):=by
  rw [←normalized_modelHaar_area_factor]
  let G:=logarithmicGraph u
  let L:=T.symm.toContinuousLinearMap
  let Y:=fun z=>a • s.position (φ z)
  let X:=s.position ∘ φ
  have eq(z:ℂ)(hz:z∈U):Y=ᶠ[𝓝 z] (fun w=>L (G w)+a • s.position p):=by
    filter_upwards [op.mem_nhds hz] with w hw
    have e:=congrArg T.symm (graph w hw)
    rw [T.symm_apply_apply] at e
    exact (sub_eq_iff_eq_add.mp e : _)
  have gSmooth(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ G z:=logarithmicGraph_contDiffAt (smoothU z hz)
  have smooth(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ Y z:=((L.contDiff.contDiffAt.comp z (gSmooth z hz)).add contDiffAt_const).congr_of_eventuallyEq (eq z hz)
  have original(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ X z:=by
    have e:X=fun w=>a⁻¹ • Y w:=funext fun w=>(inv_smul_smul₀ ap.ne' (s.position (φ w))).symm
    rw [e];exact (smooth z hz).const_smul _
  have dy(z:ℂ)(hz:z∈U):fderiv ℝ Y z=L.comp (fderiv ℝ G z):=by
    have d:HasFDerivAt (fun w=>L (G w)+a • s.position p) _ z:=
      (L.hasFDerivAt.comp z ((gSmooth z hz).differentiableAt (by simp)).hasFDerivAt).add_const _
    exact (eq z hz).fderiv_eq.trans d.fderiv
  have im(z:ℂ)(hz:z∈U):Injective (fderiv ℝ X z):=by
    have eq':fderiv ℝ Y z=a • fderiv ℝ X z:=((original z hz).differentiableAt (by simp)).hasFDerivAt.const_smul a |>.fderiv
    have gy:=logarithmicGraph_immersion ((smoothU z hz).differentiableAt (by simp))
    intro v w h
    apply gy
    apply T.symm.injective
    change ((L.comp (fderiv ℝ G z)) v)=((L.comp (fderiv ℝ G z)) w)
    rw [←dy z hz,eq'];simp only [_root_.smul_apply,h]
  obtain ⟨Φ,ph,domain⟩:=embedded_surface_parameter_partial_chart s.closedEmbedding.isEmbedding s.regular_charts ⟨U,op⟩ original im inj
  have area:=rescaled_parameter_riemannian_area_lower (s:=s) ap cp Φ op.measurableSet (show U⊆Φ.source from domain ▸ Subset.rfl)
  rw [ph] at area
  apply area
  intro z hz v
  have d:(fderiv ℝ (fun t:ℂ=>a • coordinateToEuclidean (s.position (φ t))) z v)=
      coordinateToEuclidean (L (fderiv ℝ G z v)):=by
    have h:(fun t:ℂ=>a • coordinateToEuclidean (s.position (φ t)))=coordinateToEuclidean ∘ Y:=
      funext fun t=>(map_smul coordinateToEuclidean a (s.position (φ t))).symm
    rw [h,(coordinateToEuclidean.hasFDerivAt.comp z ((smooth z hz).differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [dy z hz]
  rw [d]
  have dg:=logarithmicGraph_fderiv ((smoothU z hz).differentiableAt (by simp)) v
  change fderiv ℝ G z v=_ at dg
  rw [dg]
  have sq:=orthogonal_frame_graph_norm_squared orthogonal (v*exp z) (fderiv ℝ u z v)
  have le:‖v*exp z‖≤‖coordinateToEuclidean (T.symm ![(v*exp z).re,(v*exp z).im,fderiv ℝ u z v])‖:=
    le_of_sq_le_sq (by nlinarith only [sq,sq_nonneg (fderiv ℝ u z v)]) (norm_nonneg _)
  rw [norm_mul,Complex.norm_exp,mul_comm] at le
  exact (mul_le_mul_of_nonneg_right (rad z hz) (norm_nonneg _)).trans le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_injected_smooth_logarithmic_patch_on_any_open_domain_of_an_original_surface_has_true_rescaled_area_at_least_its_lebesgue_area_times_the_squared_inner_radius
