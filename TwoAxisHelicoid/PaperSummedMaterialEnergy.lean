import TwoAxisHelicoid.PaperMaterialFluxCancellation
import TwoAxisHelicoid.PaperMaterialLocalizedStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Topology

/-- Exact assembly of the localized true inequalities. Each local flux
may have either sign; only the pointwise cancellation of their total
is used when passing to the integral. -/
theorem nonnegative_summed_material_energy {ι : Type*} [Fintype ι] (S:Finset ℤ)
    (Q B:ι→ℤ→ℂ→ℝ) (data:∀ i,∀ s∈S,Integrable (Q i s) ∧ Integrable (B i s) ∧
       0≤(∫ z,Q i s z)+(∫ z,B i s z))
    (cancel:∀ z,∑ i,∑ s∈S,B i s z=0) :
    Integrable (fun z=>∑ i,∑ s∈S,Q i s z) ∧
      0≤∫ z,∑ i,∑ s∈S,Q i s z := by
  classical
  have exchange (F:ι→ℤ→ℂ→ℝ) (integ:∀ i,∀ s∈S,Integrable (F i s)) :
      Integrable (fun z=>∑ i,∑ s∈S,F i s z) ∧
      (∫ z,∑ i,∑ s∈S,F i s z)=∑ i,∑ s∈S,∫ z,F i s z := by
    have rows (i:ι) : Integrable (fun z=>∑ s∈S,F i s z) := integrable_finsetSum S (integ i)
    refine ⟨integrable_finsetSum Finset.univ (fun i _=>rows i),?_⟩
    rw [integral_finsetSum Finset.univ (fun i _=>rows i)]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum S (integ i))
  obtain ⟨iQ,qeq⟩:=exchange Q (fun i s hs=>(data i s hs).1)
  have beq: (∑ i,∑ s∈S,∫ z,B i s z)=0:=by
    rw [←(exchange B (fun i s hs=>(data i s hs).2.1)).2]
    simp_rw [cancel]
    simp
  have all:=Finset.sum_nonneg (s:=(Finset.univ:Finset ι)) fun i _=>
    Finset.sum_nonneg (s:=S) (fun s hs=>(data i s hs).2.2)
  simp_rw [Finset.sum_add_distrib] at all
  rw [beq,add_zero] at all
  exact ⟨iQ,qeq.symm ▸ all⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonnegative_summed_material_energy
