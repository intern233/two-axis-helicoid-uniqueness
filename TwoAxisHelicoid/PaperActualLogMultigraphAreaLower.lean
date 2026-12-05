import TwoAxisHelicoid.PaperImmersedParameterAreaLowerBound
import TwoAxisHelicoid.PaperSingularLargeMultigraphs
import TwoAxisHelicoid.EmbeddedSurfaceParameterDiffeomorph
import TwoAxisHelicoid.LogarithmicGraphRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

theorem orthogonal_frame_graph_norm_squared {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    (ort:∀v w,T v ⬝ᵥ T w=v ⬝ᵥ w) (v:ℂ) (h:ℝ) :
    ‖coordinateToEuclidean (T.symm ![v.re,v.im,h])‖^2=‖v‖^2+h^2 := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  let x:Fin 3→ℝ:=![v.re,v.im,h]
  have hd:=ort (T.symm x) (T.symm x)
  rw [T.apply_symm_apply] at hd
  change T.symm x ⬝ᵥ T.symm x=_
  rw [←hd,Complex.sq_norm,Complex.normSq_apply]
  simp [x,dotProduct,Fin.sum_univ_three];ring

/-- A genuine injected logarithmic sheet parameter has true physical area
at least the area of its horizontal projection counted on the logarithmic
domain. The open domain may wind around the same horizontal disk many times. -/
theorem actual_logarithmic_multigraph_area_lower
    {s:PaperSurface} {a:ℝ} (ap:0<a) {p:s.carrier}
    {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {φ:ℂ→s.carrier} {u:ℂ→ℝ}
    {ρ t α:ℝ} {N:ℕ} {ε:ℝ}
    (g:AlmostFlatMultigraph (fun q=>a • s.position q-a • s.position p)
      (surfaceCurvatureScale (fun q=>a • s.position q)) T φ u ρ t α N ε)
    (inj:InjOn φ (almostFlatLogRegion ρ t α N)) {U:Set ℂ}
    (op:IsOpen U) (sub:U⊆almostFlatLogRegion ρ t α N) {c:ℝ} (cp:0<c)
    (rad:∀z∈U,c≤Real.exp z.re) :
    ENNReal.ofReal (c^2/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))*(modelHaar (E:=ℂ)) U ≤
      (ENNReal.ofReal a)^2*s.physicalRiemannianArea (φ '' U) := by
  let G:=logarithmicGraph u
  let L:=T.symm.toContinuousLinearMap
  let Y:=fun z=>a • s.position (φ z)
  let X:=s.position ∘ φ
  have eq(z:ℂ)(hz:z∈U):Y=ᶠ[𝓝 z] (fun w=>L (G w)+a • s.position p):=by
    filter_upwards [op.mem_nhds hz] with w hw
    have e:=congrArg T.symm (g.graph w (sub hw))
    rw [T.symm_apply_apply] at e
    exact (sub_eq_iff_eq_add.mp e : _)
  have gSmooth(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ G z:=logarithmicGraph_contDiffAt (g.smooth z (sub hz))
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
    have gy:=logarithmicGraph_immersion ((g.smooth z (sub hz)).differentiableAt (by simp))
    intro v w h
    apply gy
    apply T.symm.injective
    change ((L.comp (fderiv ℝ G z)) v)=((L.comp (fderiv ℝ G z)) w)
    rw [←dy z hz,eq'];simp only [_root_.smul_apply,h]
  obtain ⟨Φ,ph,domain⟩:=embedded_surface_parameter_partial_chart s.closedEmbedding.isEmbedding s.regular_charts ⟨U,op⟩ original im (inj.mono sub)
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
  have dg:=logarithmicGraph_fderiv ((g.smooth z (sub hz)).differentiableAt (by simp)) v
  change fderiv ℝ G z v=_ at dg
  rw [dg]
  have sq:=orthogonal_frame_graph_norm_squared g.orthogonal (v*exp z) (fderiv ℝ u z v)
  have le:‖v*exp z‖≤‖coordinateToEuclidean (T.symm ![(v*exp z).re,(v*exp z).im,fderiv ℝ u z v])‖:=
    le_of_sq_le_sq (by nlinarith only [sq,sq_nonneg (fderiv ℝ u z v)]) (norm_nonneg _)
  rw [norm_mul,Complex.norm_exp,mul_comm] at le
  exact (mul_le_mul_of_nonneg_right (rad z hz) (norm_nonneg _)).trans le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_logarithmic_multigraph_area_lower
