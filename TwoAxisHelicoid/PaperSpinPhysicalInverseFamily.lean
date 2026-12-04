import TwoAxisHelicoid.PaperSpinInverseChartCoefficient
import TwoAxisHelicoid.PaperSpinPhysicalChartRealRegularity
import TwoAxisHelicoid.PaperSpinMovingPhysicalOverlap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Topology Metric DifferentialGeometry.Analysis
open scoped ContDiff ComplexConjugate

set_option maxHeartbeats 1000000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart

variable {X Z P:Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace P]
    {F:X→Z} {A:SpinMarkedSurfacePatch F} {p:ℝ} (W:SpinPhysicalChartWindow A p)

/-- The Jacobian factor used to pull back the spin square to the actual Beltrami
coordinate stays continuous and nonvanishing up to the outer closed disk. -/
theorem SpinPhysicalChartWindow.inverse_spin_coefficient (t:P→W.time) (ct:Continuous t)
    (time:∀ s,(t s).1∈Icc 0 1) (z:P→ℂ) (cz:Continuous z)
    (disk:∀ s,z s∈closedBall 0 (2*W.radius)) :
    Continuous (fun s=>spinMarkDz (fderiv ℝ (W.plane (t s)).symm (z s))) ∧
      ∀ s,spinMarkDz (fderiv ℝ (W.plane (t s)).symm (z s))≠0 := by
  let u (s:P):=(W.plane (t s)).symm (z s)
  have cu:Continuous u:=W.plane_inverse_joint.comp (ct.prodMk cz)
  have inside (s:P):u s∈A.src.target ∩ W.data.disk:=by
    unfold u SpinPhysicalChartWindow.plane
    exact W.inverse_valid (t s) (z s) (disk s)
  let τ (s:P):W.data.time:=⟨(t s).1,W.time_subset (t s).2⟩
  have cτ:Continuous τ:=(continuous_subtype_val.comp ct).subtype_mk _
  let a (s:P):=W.data.dz (τ s) (u s)
  let m (s:P):=spinMarkedPathCoefficient A.read ((t s).1,u s)
  let b (s:P):=m s*a s
  have ca:Continuous a:=W.data.dz_joint.comp (cτ.prodMk cu)
  have df:=(contDiffOn_infty_iff_fderiv_of_isOpen A.src.open_target).mp A.smooth |>.2
  have ds:=spinMarkedDilatation_smooth df A.positive
  have cm:Continuous m:=(Complex.continuous_ofReal.comp (continuous_subtype_val.comp ct)).mul
    (ds.continuousOn.comp_continuous cu (fun s=>(inside s).1))
  have pos (s:P):‖b s‖<‖a s‖ := by
    change ‖m s*a s‖<‖a s‖
    rw [norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (W.data.dz_ne _ _)) (A.path_norm (time s) (inside s).1)
  have eq (s:P):spinMarkDz (fderiv ℝ (W.plane (t s)).symm (z s))=conj (a s)/(a s*conj (a s)-b s*conj (b s)) := by
    have dz : HasFDerivAt (W.plane (t s)) (spinWirtingerLinear (a s) (b s)) (u s) := by
      unfold SpinPhysicalChartWindow.plane
      exact spinCenteredPlaneChart_hasFDerivAt W.data.chart (W.data.beltrami (τ s) (u s) (inside s).2)
    have dinv:=(W.plane_inverse_smooth (time s) (disk s)).differentiableAt (by simp)
    have chain:=dz.comp (z s) dinv.hasFDerivAt
    have identity:HasFDerivAt id (ContinuousLinearMap.id ℝ ℂ) (z s):=hasFDerivAt_id _
    have inv (v:ℂ):spinWirtingerLinear (a s) (b s) (fderiv ℝ (W.plane (t s)).symm (z s) v)=v := by
      have df : HasFDerivAt id ((spinWirtingerLinear (a s) (b s)).comp (fderiv ℝ (W.plane (t s)).symm (z s))) (z s) := by
        apply chain.congr_of_eventuallyEq
        filter_upwards [] with w using ((W.plane (t s)).apply_symm_apply w).symm
      exact congrArg (fun L:ℂ→L[ℝ]ℂ=>L v) (df.unique identity)
    exact (spinMark_inverse_dz (fun v=>spinWirtingerLinear_apply _ _ v) inv (pos s)).1
  have H:=spinMark_inverse_coefficient_continuous a b ca (cm.mul ca) pos
  exact ⟨H.1.congr (fun s=>(eq s).symm),fun s=>eq s ▸ H.2 s⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.inverse_spin_coefficient
