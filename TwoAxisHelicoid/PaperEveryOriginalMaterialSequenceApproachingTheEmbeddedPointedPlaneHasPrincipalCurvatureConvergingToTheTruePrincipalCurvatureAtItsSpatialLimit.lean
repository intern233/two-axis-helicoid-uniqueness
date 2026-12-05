import TwoAxisHelicoid.PaperEveryMarkedOriginalSequenceInAUnitCurvatureControlledSpatialWindowHasATrueMinimalChartLimitWithExactConvergenceOfTheMarkedPrincipalCurvatures
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- In an actual bounded-curvature zoom with embedded whole trace, every convergent
sequence of original material marks carries the limiting chart's principal curvature.
No choice of a representative sheet or approximation of the limit point is required. -/
theorem CenteredOriginalPlaneCharts.principal_curvature_of_every_approaching_original_material_sequence_converges_to_the_actual_curvature_of_the_same_pointed_plane
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)(emb:IsEmbedding F):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let κ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    range F=materialSetTrace l (fun i=>range (Z i)) →
    (∀R>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<R→κ i w≤2) →
    ∀(u:ℂ)(t:ℕ→s.carrier),Tendsto (fun i=>Z i (t i)) (l:Filter ℕ) (𝓝 (F u)) →
      Tendsto (fun i=>κ i (t i)) (l:Filter ℕ) (𝓝 (chartCurvatureScale (A.disk u).position 0)):=by
  intro X Z κ trace cur u t hit
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  have pos(i:ℕ)(w:s.carrier):coordinateToEuclidean (Y i w)=Z i w:=by simp only [Y,Z,X,comp_apply,centeredCurvatureDilation,map_smul,map_sub]
  have center:Tendsto (fun i=>Y i (t i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv (F u))):=by
    apply (surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp hit).congr
    intro i
    change surfaceCartesianEquiv (Z i (t i))=Y i (t i)
    rw [←pos];exact surfaceCartesian_toEuclidean _
  have bound:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)‖≤1→
      surfaceCurvatureScale (centeredCurvatureDilation s.position (t i) (b i)) w≤2:=by
    filter_upwards [cur (‖F u‖+3) (by positivity),hit.norm.eventually_lt_const (by linarith:‖F u‖<‖F u‖+1)] with i c near w hw
    have difference:coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)=Z i w-Z i (t i):=by
      simp only [Z,X,comp_apply,centeredCurvatureDilation,map_smul,map_sub,smul_sub]
      abel
    rw [difference,←dist_eq_norm] at hw
    have tri:=dist_triangle (Z i w) (Z i (t i)) 0
    rw [dist_zero_right,dist_zero_right] at tri
    have bw:=c w (by linarith only [tri,hw,near])
    have eq:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w
    simp only [sub_zero] at eq
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal _ _ (bp i),←eq]
    exact bw
  obtain ⟨H,h0,analytic,reg,rep,cv⟩:=every_original_sequence_of_marks_with_a_unit_curvature_window_has_an_actual_minimal_chart_with_exact_convergence_of_the_principal_curvatures s l q t b bp _ center bound
  have zero:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have loc:coordinateToEuclidean (H 0)=F u:=by rw [h0];exact surfaceCartesianEquiv.symm_apply_apply _
  have eq:=A.principal_curvature_of_any_regular_minimal_patch_with_values_in_the_embedded_trace_agrees_with_the_true_pointed_chart emb u H isOpen_ball zero (fun z hz=>⟨(analytic z hz).contDiffAt,(reg z hz).1⟩) (reg 0 zero).2 loc (by
    intro z hz
    obtain ⟨v,near⟩:=rep z hz
    rw [trace]
    apply materialSetTrace_contains_marked_limit (z:=fun i=>Z i (v i)) (Eventually.of_forall fun i=>mem_range_self (v i))
    exact (coordinateToEuclidean.continuous.continuousAt.tendsto.comp near).congr' (Eventually.of_forall fun i=>pos i _))
  rwa [←eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.principal_curvature_of_every_approaching_original_material_sequence_converges_to_the_actual_curvature_of_the_same_pointed_plane

