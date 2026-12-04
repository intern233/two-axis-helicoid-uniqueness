import TwoAxisHelicoid.PaperMeasurableLogTrace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology MeasureTheory
open scoped Topology ContDiff

theorem deckLogTraceError_nonnegative {ι:Type} [Fintype ι] [DecidableEq ι]
    (p:ι→ℂ) (n:ℕ) (z V:ℂ) : 0≤deckLogTraceError p n z V:=tsum_nonneg fun _=>sq_nonneg _

theorem deckLogTraceError_bound : ∃ C:ℝ,0≤C ∧
    ∀ {ι:Type} [Fintype ι] [DecidableEq ι] (p:ι→ℂ) (n:ℕ) [NeZero n] (z V:ℂ),
      deckLogTraceError p n z V ≤ (Fintype.card ι:ℝ)*(C/(n:ℝ)^2)*(∑ i,(logAngularSpeed p z V i)^2) := by
  obtain ⟨C,C0,energy⟩:=deckTensor_directional_dirichlet
  refine ⟨C,C0,?_⟩
  intro ι fi de p n nn z V
  let x:=principalLogAngles p z
  let v:=logAngularSpeed p z V
  let q:=fun (s:ℝ) i=>x i+s*v i
  have h (i:ι):HasDerivAt (fun s=>q s i) (v i) 0:=by
    simpa [q] using (((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i))
  have H:=energy n h
  have d (k:ι→ℤ):deriv (fun s=>deckTensorWeight n (q s) k) 0=∑ i,deckTensorPartial n x k i*v i:=by
    rw [(deckTensorWeight_hasDerivAt n q v 0 h k).deriv]
    simp [q]
  simpa only [d,deckLogTraceError,x,v] using H

def logTestRay (z V:ℂ) (s:ℝ):ℂ:=z+(s:ℂ)*V

theorem logTestRay_deriv (z V:ℂ):HasDerivAt (logTestRay z V) V 0:=by
  change HasDerivAt (fun s:ℝ=>z+(s:ℂ)*V) V 0
  simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=0)).mul_const V).const_add z

def logCoverTestDirichletTrace {ι:Type} [Fintype ι] (p:ι→ℂ) (n:ℕ) (φ:ℂ→ℝ) (z V:ℂ):ℝ:=
  ∑' w:punctureLogFiber p z,
    (deriv (fun s=>φ (logTestRay z V s)*localLogWeight p z n w (logTestRay z V s)) 0)^2

theorem logCoverTestDirichletTrace_eq {ι:Type} [Fintype ι] [DecidableEq ι] (p:ι→ℂ) (n:ℕ) [NeZero n]
    (φ:ℂ→ℝ) (z V:ℂ) (away:∀i,z≠p i) (sf:DifferentiableAt ℝ φ z) :
    logCoverTestDirichletTrace p n φ z V=((fderiv ℝ φ z) V)^2+(φ z)^2*deckLogTraceError p n z V := by
  have center:logTestRay z V 0=z:=by simp [logTestRay]
  have atc:HasFDerivAt φ (fderiv ℝ φ z) (logTestRay z V 0):=center.symm ▸ sf.hasFDerivAt
  have dφ:=atc.comp_hasDerivAt 0 (logTestRay_deriv z V)
  have H:=actualLogFiber_localization p z away n (logTestRay_deriv z V) center dφ
  rw [actualLogFiber_dirichlet_eq_trace p z away n (logTestRay_deriv z V) center] at H
  simpa only [logCoverTestDirichletTrace,Function.comp_apply,center] using H

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deckLogTraceError_bound
#print axioms TwoAxisHelicoid.Paper.logCoverTestDirichletTrace_eq
