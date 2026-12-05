import TwoAxisHelicoid.PaperScaledPhysicalCurveNormalVariation
import TwoAxisHelicoid.MinimalNormalParameterDerivative
import TwoAxisHelicoid.PaperEqualDifferentialSpeedsControlAllSufficientlyShortMaterialChords
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- A centered chord estimate for the actual continuous unit normal, valid at each point where the rescaled curvature is controlled. The estimate requires no differentiability along any path. -/
theorem the_true_normal_has_local_centered_chord_slope_bounded_by_twice_any_positive_upper_bound_for_its_rescaled_curvature_at_the_center (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a B:ℝ}(ap:0<a)(bp:0<B)(p:s.carrier)
    (small:surfaceCurvatureScale (fun w=>a • s.position w) p≤B):
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let F:=fun w:s.carrier=>ν (coordinateToEuclidean (s.position w))
    ∀ᶠ w in 𝓝 p,dist (F w) (F p)≤(2*B)*dist (X w) (X p):=by
  intro X F
  let e:=chartAt ℂ p
  let z:=e p
  have ps:p∈e.source:=mem_chart_source ℂ p
  have ez:e.symm z=p:=e.left_inv ps
  have data:=s.regular_charts p z (e.map_source ps)
  have dx:DifferentiableAt ℝ (s.position ∘ e.symm) z:=data.1.differentiableAt (by simp)
  let H:=coordinateToEuclidean ∘ (s.position ∘ e.symm)
  let G:=F ∘ e.symm
  let D:=fderiv ℝ H z
  have df:HasFDerivAt H D z:=(coordinateToEuclidean.differentiableAt.comp z dx).hasFDerivAt
  have inj:Injective D:=by
    dsimp only [D,H]
    rw [fderiv_comp z coordinateToEuclidean.differentiableAt dx,coordinateToEuclidean.fderiv]
    exact surfaceCartesianEquiv.symm.injective.comp data.2
  obtain ⟨cont,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨A,dg,law⟩:=minimal_normal_parameter_derivative s.closedEmbedding.isEmbedding s.regular_charts s.minimal cont un orth df
  have ce:surfaceCurvatureScale (fun w=>a • s.position w) p=surfaceCurvatureScale s.position p/a:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 p
  have cur:surfaceCurvatureScale s.position (e.symm z)≤B*a:=by rw [ez];exact (div_le_iff₀ ap).mp (ce ▸ small)
  let c:=B*a
  have cp:0<c:=mul_pos bp ap
  have injc:Injective (c • D):=by
    intro u v eq
    apply inj
    exact (smul_right_injective _ cp.ne') (show c • D u=c • D v from eq)
  have speed(v:ℂ):‖A v‖≤‖(c • D) v‖:=by
    rw [(law v).1]
    change _≤‖c • D v‖
    rw [norm_smul,Real.norm_of_nonneg cp.le]
    exact mul_le_mul_of_nonneg_right cur (norm_nonneg _)
  have near:=equal_differential_speeds_bound_centered_chords (df.const_smul c) dg injc speed (by norm_num:1<(2:ℝ))
  have et:Tendsto e (𝓝 p) (𝓝 z):=e.continuousAt ps
  filter_upwards [et.eventually near,e.open_source.mem_nhds ps] with w bound ws
  change dist (F (e.symm (e w))) (F (e.symm z))≤2*dist (c • coordinateToEuclidean (s.position (e.symm (e w)))) (c • coordinateToEuclidean (s.position (e.symm z))) at bound
  rw [e.left_inv ws,ez,dist_smul₀,Real.norm_of_nonneg cp.le] at bound
  dsimp only [X]
  rw [dist_smul₀,Real.norm_of_nonneg ap.le]
  exact bound.trans_eq (by dsimp only [c];ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_normal_has_local_centered_chord_slope_bounded_by_twice_any_positive_upper_bound_for_its_rescaled_curvature_at_the_center
