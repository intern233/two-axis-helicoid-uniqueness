import TwoAxisHelicoid.PaperSpinFinitePhysicalWindow

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Filter Metric
open scoped ComplexConjugate ContDiff

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {F : X→Z}

theorem SpinMarkedSurfacePatch.path_norm (A : SpinMarkedSurfacePatch F) {t : ℝ}
    (ht : t∈Icc 0 1) {z : ℂ} (hz : z∈A.src.target) : ‖spinMarkedPathCoefficient A.read (t,z)‖ < 1 := by
  change ‖(t:ℂ)*spinMarkedDilatation (fderiv ℝ A.read z)‖ < 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (spinMarkedDilatation_norm_lt_one (A.positive z hz))

variable {A B : SpinMarkedSurfacePatch F} {p q : ℝ} (W : SpinPhysicalChartWindow A p) (V : SpinPhysicalChartWindow B q)

theorem SpinPhysicalChartWindow.chart_source_disk (t : W.time) {x : X} (hx : x∈(W.chart t).source) :
    A.src x∈W.data.disk := by
  have h := (W.inverse_valid t (W.chart t x) (ball_subset_closedBall ((W.chart t).map_source hx))).2
  change (W.plane t).symm (W.plane t (A.src x))∈W.data.disk at h
  rwa [Homeomorph.symm_apply_apply] at h

theorem SpinPhysicalChartWindow.holomorphic_change {t : ℝ} (ht : t∈Icc 0 1) (tW : t∈W.time) (tV : t∈V.time)
    (hsrc : ∀ u∈(A.sourceChange B).source, DifferentiableAt ℂ (A.sourceChange B) u)
    (htgt : ∀ u∈(A.targetChange B).source, ∃ v≠0, HasDerivAt (A.targetChange B) v u)
    (z : ℂ) (hz : z∈((W.chart ⟨t,tW⟩).symm.trans (V.chart ⟨t,tV⟩)).source) :
    DifferentiableAt ℂ ((W.chart ⟨t,tW⟩).symm.trans (V.chart ⟨t,tV⟩)) z := by
  let e := W.plane ⟨t,tW⟩
  let f := V.plane ⟨t,tV⟩
  let u := e.symm z
  have hu : u∈A.src.target ∩ W.data.disk := W.inverse_valid ⟨t,tW⟩ z (ball_subset_closedBall hz.1)
  have hs : u ∈ (A.sourceChange B).source := ⟨hu.1,hz.2.1⟩
  have hv : A.sourceChange B u∈V.data.disk := V.chart_source_disk ⟨t,tV⟩ hz.2
  obtain ⟨v,vn,dv⟩ := htgt _ (A.targetChange_inside B hs)
  have ds := (hsrc u hs).hasDerivAt
  have cov := A.coefficient_change B hs ds dv vn t
  have ed := spinCenteredPlaneChart_hasFDerivAt W.data.chart (W.data.beltrami ⟨t,W.time_subset tW⟩ u hu.2)
  have fd := spinCenteredPlaneChart_hasFDerivAt V.data.chart (V.data.beltrami ⟨t,V.time_subset tV⟩ (A.sourceChange B u) hv)
  have hc := spinBeltramiChart_transition (e:=e) (f:=f) (W.data.dz_ne ⟨t,W.time_subset tW⟩ u)
    (A.path_norm ht hu.1) ed fd ds cov
  change DifferentiableAt ℂ (fun y=>f (A.sourceChange B (e.symm y))) z
  exact (e.apply_symm_apply z) ▸ hc

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.holomorphic_change
