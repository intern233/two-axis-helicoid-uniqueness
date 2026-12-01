import TwoAxisHelicoid.PaperWeakIsothermalCharts
import TwoAxisHelicoid.PaperOrientedTangentComplex
import TwoAxisHelicoid.PaperTwoLinesGeometry

/-! The frozen geometric induced-complex-structure definition implies
the weak oriented isothermal chart predicate, using actual derivatives. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set
open scoped RealInnerProductSpace ContDiff Manifold
set_option maxHeartbeats 1400000

theorem oriented_conformal_metric_factor (D : ℂ →L[ℝ] E3)
    (orth : ⟪D 1,D I⟫=0) (length : ‖D 1‖=‖D I‖) (v : ℂ) :
    ⟪D v,D v⟫=‖D 1‖^2*normSq v := by
  rw [paper_real_linear_complex_expansion D v]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  have orth' : ⟪D I,D 1⟫=0 := by rw [real_inner_comm];exact orth
  rw [orth,orth',real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← length,normSq_apply]
  ring

theorem induced_complex_chart_weak {M : Set E3} {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ d∈atlas ℂ M,WeakOrientedIsothermalChart
      (fun x : M => WithLp.ofLp (x:E3)) (fun x : M => WithLp.ofLp (N x)) d := by
  let _:=S
  intro d hd w hw
  obtain ⟨D,hD,h1,orth,length,c,hc,hor⟩ := hS.2 d hd w hw
  let C:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hFD : HasFDerivAt ((fun x : M => WithLp.ofLp (x:E3)) ∘ d.symm)
      (C.toContinuousLinearMap.comp D) w := C.hasFDerivAt.comp w hD
  refine ⟨hFD.differentiableAt,⟨‖D 1‖^2,sq_pos_of_pos (norm_pos_iff.mpr h1),?_⟩,?_⟩
  · intro v
    rw [hFD.fderiv]
    change WithLp.ofLp (D v) ⬝ᵥ WithLp.ofLp (D v)=_
    rw [← inner_eq_dot]
    exact oriented_conformal_metric_factor D orth length v
  · unfold surfaceTangentCross
    rw [hFD.fderiv]
    change 0<(WithLp.ofLp (D 1) ⨯₃ WithLp.ofLp (D I)) ⬝ᵥ WithLp.ofLp (N (d.symm w))
    have h : 0<⟪cross3 (D 1) (D I),N (d.symm w)⟫ := by
      rw [hor,real_inner_smul_left,real_inner_self_eq_norm_sq,unit _ (d.symm w).2]
      simpa using hc
    rw [inner_eq_dot] at h
    exact h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.oriented_conformal_metric_factor
#print axioms TwoAxisHelicoid.Paper.induced_complex_chart_weak
