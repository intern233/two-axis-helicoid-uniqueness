import TwoAxisHelicoid.MinimalGraphCurvatureEstimate
import TwoAxisHelicoid.EmbeddedMinimalParametrization
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.OneSidedDiskRigidFrame
import TwoAxisHelicoid.OrthogonalMeanCurvature

set_option maxHeartbeats 2000000

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology Matrix
open scoped Topology ContDiff Matrix

/-- If an actual smooth graph parametrizes part of an embedded minimal
surface, its height satisfies the minimal graph equation. This derives
the equation from the original surface, rather than supplying a separate
PDE assumption about the graph. -/
theorem embedded_actual_graph_minimal_equation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedding : IsEmbedding Y)
    (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p,
      coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {f : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth : ∀ z∈U, ContDiffAt ℝ ∞ u z)
    (actual : ∀ z∈U, Y (f z)=euclideanGraph u z) :
    ∀ z∈U, MinimalGraphEquation u z := by
  intro z hz
  have equal : Y ∘ f=ᶠ[𝓝 z] euclideanGraph u := by
    filter_upwards [openU.mem_nhds hz] with w hw
    exact actual w hw
  have sf : ContDiffAt ℝ ∞ (Y ∘ f) z :=
    (euclideanGraph_contDiffAt (smooth z hz)).congr_of_eventuallyEq equal
  have zero := embedded_minimal_surface_parameter embedding regular minimal sf
  rw [coordinateMeanCurvature_congr equal] at zero
  exact (euclideanGraph_zero_mean_curvature_iff ((smooth z hz).of_le (by norm_num))).mp zero

/-- The graph's actual curvature is exactly that of the original point.
The change into the original chart is derived from the embedded graph
map; no orientation or auxiliary continuous unit normal is required. -/
theorem embedded_actual_graph_curvature_scale
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedding : IsEmbedding Y)
    (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p,
      coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {f : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth : ∀ z∈U, ContDiffAt ℝ ∞ u z)
    (actual : ∀ z∈U, Y (f z)=euclideanGraph u z) {a : ℂ} (inside : a∈U) :
    chartCurvatureScale (euclideanGraph u) a=surfaceCurvatureScale Y (f a) := by
  let e := chartAt ℂ (f a)
  have source : f a∈e.source := mem_chart_source ℂ (f a)
  have equal : Y ∘ f=ᶠ[𝓝 a] euclideanGraph u := by
    filter_upwards [openU.mem_nhds inside] with w hw
    exact actual w hw
  have sf : ContDiffAt ℝ ∞ (Y ∘ f) a :=
    (euclideanGraph_contDiffAt (smooth a inside)).congr_of_eventuallyEq equal
  have cf : ContinuousAt f a := embedding.isInducing.continuousAt_iff.mpr sf.continuousAt
  have transition : ContDiffAt ℝ ∞ (e ∘ f) a :=
    embedded_surface_parameter_chart_smooth embedding (regular (f a)) source sf
  have germ : euclideanGraph u=ᶠ[𝓝 a] (Y ∘ e.symm) ∘ (e ∘ f) := by
    filter_upwards [openU.mem_nhds inside,cf.eventually (e.open_source.mem_nhds source)] with w hw he
    exact (actual w hw).symm.trans (congrArg Y (e.left_inv he)).symm
  have graphRegular (z : ℂ) (hz : z∈U) :
      ContDiffAt ℝ ∞ (euclideanGraph u) z ∧
        Function.Injective (fderiv ℝ (euclideanGraph u) z) :=
    ⟨euclideanGraph_contDiffAt (smooth z hz),
      euclideanGraph_immersion ((smooth z hz).differentiableAt (by simp))⟩
  have graphMinimal : coordinateMeanCurvature (euclideanGraph u) a=0 :=
    (euclideanGraph_zero_mean_curvature_iff ((smooth a inside).of_le (by norm_num))).mpr
      (embedded_actual_graph_minimal_equation embedding regular minimal openU smooth actual a inside)
  change chartCurvatureScale (euclideanGraph u) a=
    chartCurvatureScale (Y ∘ e.symm) (e (f a))
  exact local_minimal_curvature_scale_of_change
    (X := euclideanGraph u) (Y := Y ∘ e.symm) (k := e ∘ f) (z := a)
    openU e.open_target graphRegular
    (regular (f a)) inside (e.map_source source) graphMinimal (minimal (f a)) germ
    (transition.of_le (by norm_num))

/-- A complete base disk of an actual smooth graph gives a curvature
bound on the original embedded minimal surface. Height, slope, stability
and prior curvature bounds are not inputs. The graph must still be
constructed on the displayed disk; mere local graphicality is weaker. -/
theorem embedded_actual_graph_disk_curvature_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedding : IsEmbedding Y)
    (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p,
      coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {f : ℂ → M} {u : ℂ → ℝ} {a : ℂ} {R : ℝ} (positive : 0<R)
    (smooth : ∀ z∈ball a R, ContDiffAt ℝ ∞ u z)
    (actual : ∀ z∈ball a R, Y (f z)=euclideanGraph u z) :
    surfaceCurvatureScale Y (f a)≤3072/R := by
  have equation := embedded_actual_graph_minimal_equation embedding regular minimal
    isOpen_ball smooth actual
  have bound := minimal_graph_disk_curvature_bound positive smooth equation
  rwa [embedded_actual_graph_curvature_scale embedding regular minimal isOpen_ball smooth actual
    (mem_ball_self positive)] at bound

/-- The same disk estimate bounds the actual unit-normal derivative in
every direction of the original chart, ready for the physical end-bound
predicate. -/
theorem embedded_actual_graph_disk_normal_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedding : IsEmbedding Y)
    (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p,
      coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {f : ℂ → M} {u : ℂ → ℝ} {a : ℂ} {R : ℝ} (positive : 0<R)
    (smooth : ∀ z∈ball a R, ContDiffAt ℝ ∞ u z)
    (actual : ∀ z∈ball a R, Y (f z)=euclideanGraph u z) (v : ℂ) :
    let e := chartAt ℂ (f a)
    ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e (f a)) v‖≤
      (3072/R)*‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e (f a)) v)‖ := by
  intro e
  apply (regular_minimal_chart_scale_bound_iff (regular (f a))
    (e.map_source (mem_chart_source ℂ (f a))) (minimal (f a))).mpr
    (embedded_actual_graph_disk_curvature_bound embedding regular minimal positive smooth actual) v

/-- A graph constructed after a proper rigid change of frame bounds the
unit-normal derivative in the original frame. This is the direct return
map from the normalized thin-disk graph to the physical surface. -/
theorem embedded_actual_rigid_graph_disk_normal_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedding : IsEmbedding Y)
    (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p,
      coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (ortho : ∀ x y, T x ⬝ᵥ T y=x ⬝ᵥ y)
    (cross : ∀ x y, T x ⨯₃ T y=T (x ⨯₃ y)) (b : Fin 3 → ℝ)
    {f : ℂ → M} {u : ℂ → ℝ} {a : ℂ} {R : ℝ} (positive : 0<R)
    (smooth : ∀ z∈ball a R, ContDiffAt ℝ ∞ u z)
    (actual : ∀ z∈ball a R, b+T (Y (f z))=euclideanGraph u z) (v : ℂ) :
    let e := chartAt ℂ (f a)
    ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e (f a)) v‖≤
      (3072/R)*‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e (f a)) v)‖ := by
  intro e
  let W := fun q : M => b+T (Y q)
  have derivative (q : M) (z w : ℂ) :
      fderiv ℝ (W ∘ (chartAt ℂ q).symm) z w=
        T (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z w) := by
    change fderiv ℝ (fun t => b+(T ∘ (Y ∘ (chartAt ℂ q).symm)) t) z w=_
    rw [fderiv_const_add,T.comp_fderiv]
    rfl
  have movedReg (q : M) : RegularImmersionChart W (chartAt ℂ q) := by
    intro z hz
    obtain ⟨sm,inj⟩ := regular q z hz
    refine ⟨contDiffAt_const.add (T.contDiff.contDiffAt.comp z sm),?_⟩
    intro x y eq
    apply inj
    apply T.injective
    simpa only [derivative] using eq
  have movedMin (q : M) := coordinate_minimal_orthogonal_affine T ortho b (minimal q)
  have movedEmb : IsEmbedding W := (Homeomorph.addLeft b).isEmbedding.comp
    (T.toHomeomorph.isEmbedding.comp embedding)
  have bound := embedded_actual_graph_disk_normal_bound movedEmb movedReg movedMin
    positive smooth actual v
  change ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ e.symm)) (e (f a)) v‖≤
    (3072/R)*‖coordinateToEuclidean (fderiv ℝ (W ∘ e.symm) (e (f a)) v)‖ at bound
  have normal := disk_rigid_frame_normal_speed T ortho cross b (Y ∘ e.symm) (e (f a)) v
  change ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ e.symm)) (e (f a)) v‖=_ at normal
  rw [normal] at bound
  have speed : ‖coordinateToEuclidean (fderiv ℝ (W ∘ e.symm) (e (f a)) v)‖=
      ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e (f a)) v)‖ := by
    change ‖coordinateToEuclidean
      (fderiv ℝ (W ∘ (chartAt ℂ (f a)).symm) (e (f a)) v)‖=_
    rw [derivative,euclidean_speed_of_orthogonal_frame ortho]
  rwa [speed] at bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_actual_graph_minimal_equation
#print axioms TwoAxisHelicoid.embedded_actual_graph_curvature_scale
#print axioms TwoAxisHelicoid.embedded_actual_graph_disk_curvature_bound
#print axioms TwoAxisHelicoid.embedded_actual_graph_disk_normal_bound
#print axioms TwoAxisHelicoid.embedded_actual_rigid_graph_disk_normal_bound
