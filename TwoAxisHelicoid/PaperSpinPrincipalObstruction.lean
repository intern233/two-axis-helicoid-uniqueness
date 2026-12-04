import TwoAxisHelicoid.PaperActualSpinJetIntersection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Module LinearMap

variable {D H V : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup V] [Module ℂ V]
variable (J : D →ₗ[ℂ] V × Module.Dual ℂ V)
abbrev spinLaurentPrincipal := (LinearMap.snd ℂ V (Module.Dual ℂ V)).comp J
variable (e : H ≃ₗ[ℂ] LinearMap.ker (spinLaurentPrincipal J))

/-- Holomorphic spin sections are evaluated in regular Taylor coordinates
through their actual identification with the zero-principal-part subspace. -/
def regularSpinTaylorJet : H →ₗ[ℂ] V :=
  (LinearMap.fst ℂ V (Module.Dual ℂ V)).comp (J.comp ((LinearMap.ker (spinLaurentPrincipal J)).subtype.comp e.toLinearMap))

theorem regularSpinTaylorJet_injective (inj : Function.Injective J) : Function.Injective (regularSpinTaylorJet J e) := by
  intro a b h
  apply e.injective
  apply Subtype.ext
  apply inj
  apply Prod.ext
  · exact h
  · exact (e a).property.trans (e b).property.symm

/-- Residue against all global holomorphic spinors gives the concrete
obstruction to prescribing a principal part. It has full dual H⁰ as target,
and its kernel equals the space of attainable principal parts precisely when
the missing Riemann lower bound holds. -/
theorem spinPrincipalResidueObstruction [FiniteDimensional ℂ D] [FiniteDimensional ℂ H]
    [FiniteDimensional ℂ V] (inj : Function.Injective J)
    (iso : ∀ s t : D, (J s).2 (J t).1 + (J t).2 (J s).1=0) :
    let G := regularSpinTaylorJet J e
    let O := G.dualMap
    Function.Surjective O ∧ LinearMap.range (spinLaurentPrincipal J) ≤ LinearMap.ker O ∧
      finrank ℂ (LinearMap.ker O) + finrank ℂ H = finrank ℂ V ∧
      (LinearMap.range (spinLaurentPrincipal J) = LinearMap.ker O ↔ finrank ℂ V ≤ finrank ℂ D) := by
  intro G O
  have sur : Function.Surjective O := LinearMap.dualMap_surjective_of_injective (regularSpinTaylorJet_injective J e inj)
  have inc : LinearMap.range (spinLaurentPrincipal J) ≤ LinearMap.ker O := by
    rintro part ⟨s,rfl⟩
    apply LinearMap.ext
    intro S
    have zero : (J (e S).val).2 = 0 := (e S).property
    have pair := iso s (e S).val
    rw [zero] at pair
    change (J s).2 (J (e S).val).1 = 0
    simpa only [LinearMap.zero_apply,add_zero] using pair
  have dim := O.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Subspace.dual_finrank_eq,Subspace.dual_finrank_eq,add_comm] at dim
  have sum := (spinLaurentPrincipal J).finrank_range_add_finrank_ker
  rw [← e.finrank_eq] at sum
  refine ⟨sur,inc,dim,?_⟩
  constructor
  · intro same
    rw [same] at sum
    exact le_of_eq (dim.symm.trans sum)
  · intro lower
    apply Submodule.eq_of_le_of_finrank_le inc
    omega

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regularSpinTaylorJet_injective
#print axioms TwoAxisHelicoid.Paper.spinPrincipalResidueObstruction
