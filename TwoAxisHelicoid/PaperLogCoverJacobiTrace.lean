import TwoAxisHelicoid.PaperLogTraceIntegralControl
import TwoAxisHelicoid.PaperFCSGroundStateEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology MeasureTheory
open scoped Topology ContDiff

def logCoverJacobiTrace {ι:Type} [Fintype ι] (p:ι→ℂ) (n:ℕ) (P φ:ℂ→ℝ) (z:ℂ) : ℝ :=
  logCoverTestDirichletTrace p n φ z 1+logCoverTestDirichletTrace p n φ z Complex.I-
    P z*∑' u:punctureLogFiber p z,(φ z*actualLogFiberWeight p z n u)^2

theorem logCoverJacobiTrace_eq {ι:Type} [Fintype ι] [DecidableEq ι] (p:ι→ℂ) (n:ℕ) [NeZero n]
    (P φ:ℂ→ℝ) (sf:Differentiable ℝ φ) (away:∀ z∈tsupport φ,∀i,z≠p i) (z:ℂ) :
    logCoverJacobiTrace p n P φ z=planeGradientSq φ z-P z*(φ z)^2+
       (φ z)^2*deckLogTraceError p n z 1+(φ z)^2*deckLogTraceError p n z Complex.I := by
  by_cases regular:∀i,z≠p i
  · have mass : (∑' u:punctureLogFiber p z,(φ z*actualLogFiberWeight p z n u)^2)=(φ z)^2 := by
      simp only [mul_pow,tsum_mul_left,actualLogFiberWeight_partition p z regular n,mul_one]
    rw [logCoverJacobiTrace,mass,logCoverTestDirichletTrace_eq p n φ z 1 regular (sf z),
      logCoverTestDirichletTrace_eq p n φ z Complex.I regular (sf z)]
    unfold planeGradientSq planePartial
    ring
  · obtain ⟨i,hi⟩:=not_forall.mp regular
    have eq:z=p i:=not_ne_iff.mp hi
    have out:z∉tsupport φ:=fun yes=>hi (away z yes i)
    let _ : IsEmpty (punctureLogFiber p z):=⟨fun u=>Complex.exp_ne_zero _ ((u.2 i).trans (sub_eq_zero.mpr eq))⟩
    simp [logCoverJacobiTrace,logCoverTestDirichletTrace,planeGradientSq,planePartial,
      fderiv_of_notMem_tsupport ℝ out,image_eq_zero_of_notMem_tsupport out]

/-- Integrability of the original Jacobi test with the potential only
assumed continuous in the open chart containing its support. -/
theorem compact_log_base_jacobi_integrable {U:Set ℂ} (op:IsOpen U) (P φ:ℂ→ℝ)
    (cP:ContinuousOn P U) (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆U):
    Integrable (fun z=>planeGradientSq φ z-P z*(φ z)^2) := by
  have off (z:ℂ) (out:z∉tsupport φ):P z*(φ z)^2=0:=by simp [image_eq_zero_of_notMem_tsupport out]
  have c:Continuous (fun z=>P z*(φ z)^2):=continuous_iff_continuousAt.mpr fun z=>by
    by_cases inside:z∈tsupport φ
    · exact (cP.continuousAt (op.mem_nhds (sub inside))).mul (sf.continuous.continuousAt.pow 2)
    · exact continuousAt_const.congr_of_eventuallyEq
        (mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds inside) (fun w hw=>off w hw))
  have iP : Integrable (fun z=>P z*(φ z)^2):=c.integrable_of_hasCompactSupport (HasCompactSupport.intro cf off)
  have d (v:ℂ):Integrable (fun z=>(planePartial v φ z)^2):=by
    have h:Continuous (planePartial v φ):=(sf.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (h.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro cf
      (fun z hz=>by simp [planePartial,fderiv_of_notMem_tsupport ℝ hz]))
  exact ((d 1).add (d Complex.I)).sub iP

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.logCoverJacobiTrace_eq
#print axioms TwoAxisHelicoid.Paper.compact_log_base_jacobi_integrable
