import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.MinimalGraphCurvatureEstimate
import TwoAxisHelicoid.PositiveMinimalGraphCurvature

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology Matrix
open scoped Topology ContDiff

private theorem translation_curvature {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U)
    (regular : ∀ z∈U, ContDiffAt ℝ ∞ X z ∧ Function.Injective (fderiv ℝ X z))
    {a : ℂ} (inside : a∈U) (minimal : coordinateMeanCurvature X a=0) (c : Fin 3 → ℝ) :
    chartCurvatureScale (fun z => X z-c) a=chartCurvatureScale X a := by
  let e := OpenPartialHomeomorph.ofSet U openU
  have re : RegularImmersionChart X e := regular
  have h := minimal_chart_curvature_scale_positive_dilation re inside minimal (a:=1) zero_lt_one c
  change chartCurvatureScale (fun z => (1:ℝ) • (X z-c)) a=chartCurvatureScale X a/1 at h
  simpa only [one_smul,div_one] using h

/-- Curvature of the actual logarithmic parametrization equals curvature
of the constructed Cartesian branch at its center. -/
theorem logarithmic_graph_branch_curvature {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z∈ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z∈ball a 1, coordinateMeanCurvature (logarithmicGraph u) z=0) :
    chartCurvatureScale (euclideanGraph (u ∘ logarithmicGraphBranch a)) 0=
      chartCurvatureScale (logarithmicGraph u) a := by
  let s := logarithmicGraphBranch a
  let v := u ∘ s
  let c : Fin 3 → ℝ := ![(exp a).re,(exp a).im,0]
  let Y := fun z => logarithmicGraph u z-c
  let r := ‖exp a‖/2
  have rp : 0<r := div_pos (norm_pos_iff.mpr (exp_ne_zero a)) (by norm_num)
  have origin : (0:ℂ)∈ball 0 r := mem_ball_self rp
  have center : s 0=a := logarithmicGraphBranch_center a
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  have rx (w : ℂ) (hw : w∈ball 0 r) :
      ContDiffAt ℝ ∞ (euclideanGraph v) w ∧ Function.Injective (fderiv ℝ (euclideanGraph v) w) :=
    ⟨euclideanGraph_contDiffAt (data w hw).1,
      euclideanGraph_immersion ((data w hw).1.differentiableAt (by simp))⟩
  have regular (z : ℂ) (hz : z∈ball a 1) :
      ContDiffAt ℝ ∞ (logarithmicGraph u) z ∧ Function.Injective (fderiv ℝ (logarithmicGraph u) z) :=
    ⟨logarithmicGraph_contDiffAt (smooth z hz),
      logarithmicGraph_immersion ((smooth z hz).differentiableAt (by simp))⟩
  have ry (z : ℂ) (hz : z∈ball a 1) :
      ContDiffAt ℝ ∞ Y z ∧ Function.Injective (fderiv ℝ Y z) := by
    refine ⟨(regular z hz).1.sub contDiffAt_const,?_⟩
    have d := (((regular z hz).1.differentiableAt (by simp)).hasFDerivAt.sub_const c).fderiv
    change Function.Injective (fderiv ℝ (fun w => logarithmicGraph u w-c) z)
    rw [d]
    exact (regular z hz).2
  have sy (z : ℂ) (hz : z∈ball a 1) : coordinateMeanCurvature Y z=0 := by
    simpa only [one_smul] using coordinate_minimal_dilation_translation
      (a:=1) one_ne_zero c (minimal z hz)
  have germ : euclideanGraph v=ᶠ[𝓝 0] Y ∘ s := by
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with w hw
    have eq := (data w hw).2.2
    change euclideanGraph v w=logarithmicGraph u (s w)-c
    change logarithmicGraph u (s w)=c+euclideanGraph v w at eq
    rw [eq]
    abel
  have target : s 0∈ball a 1 := by rw [center]; exact mem_ball_self zero_lt_one
  have ss : ContDiffAt ℝ 2 s 0 :=
    (logarithmicGraphBranch_control origin).2.1.contDiffAt.restrict_scalars ℝ
  have same := local_minimal_curvature_scale_of_change isOpen_ball isOpen_ball rx ry origin target
    ((euclideanGraph_zero_mean_curvature_iff ((data 0 origin).1.of_le (by norm_num))).mpr (data 0 origin).2.1)
    (sy _ target) germ ss
  rw [center,translation_curvature isOpen_ball regular (mem_ball_self zero_lt_one)
    (minimal a (mem_ball_self zero_lt_one)) c] at same
  exact same

/-- Every actual minimal log-graph has curvature decay away from its
horizontal axis on points with unit log-coordinate room. No slope or
curvature estimate is assumed. -/
theorem logarithmic_minimal_graph_curvature_bound {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z∈ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z∈ball a 1, coordinateMeanCurvature (logarithmicGraph u) z=0) :
    chartCurvatureScale (logarithmicGraph u) a≤6144/‖exp a‖ := by
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  have bound := minimal_graph_disk_curvature_bound
    (a:=0) (R:=‖exp a‖/2) (by have h := norm_pos_iff.mpr (exp_ne_zero a); positivity)
    (fun w hw => (data w hw).1) (fun w hw => (data w hw).2.1)
  rw [logarithmic_graph_branch_curvature smooth minimal] at bound
  convert bound using 1; ring

/-- For a positive actual multivalued graph, curvature also decays with
its height-to-radius ratio. This concerns already constructed graphs;
existence of such a graph in an arbitrary embedded disk is separate. -/
theorem positive_logarithmic_minimal_graph_curvature {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z∈ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z∈ball a 1, coordinateMeanCurvature (logarithmicGraph u) z=0)
    (positive : ∀ z∈ball a 1, 0<u z) :
    chartCurvatureScale (logarithmicGraph u) a≤6291456*u a/‖exp a‖^2 := by
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  have bound := positive_minimal_graph_disk_curvature
    (a:=0) (R:=‖exp a‖/2) (by have h := norm_pos_iff.mpr (exp_ne_zero a); positivity)
    (fun w hw => (data w hw).1) (fun w hw => (data w hw).2.1)
    (fun w hw => positive _ (logarithmicGraphBranch_control hw).1)
  rw [logarithmic_graph_branch_curvature smooth minimal] at bound
  change chartCurvatureScale (logarithmicGraph u) a≤
    1572864*u (logarithmicGraphBranch a 0)/(‖exp a‖/2)^2 at bound
  rw [logarithmicGraphBranch_center] at bound
  convert bound using 1; field_simp; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.logarithmic_graph_branch_curvature
#print axioms TwoAxisHelicoid.logarithmic_minimal_graph_curvature_bound
#print axioms TwoAxisHelicoid.positive_logarithmic_minimal_graph_curvature
