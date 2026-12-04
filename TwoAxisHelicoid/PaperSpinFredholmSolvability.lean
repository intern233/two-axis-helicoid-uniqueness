import TwoAxisHelicoid.PaperSpinApproximableKernel
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Module
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The identity plus a norm-approximable integral remainder has closed
finite-codimensional range. The finite approximants need no uniform rank bound. -/
theorem spinFredholm_of_approximable_error (E : X →L[ℂ] X)
    (approx : ∀ eps : ℝ,0<eps → ∃ F : X →L[ℂ] X,F.toLinearMap.HasFiniteRange ∧ ‖E-F‖<eps) :
    (ContinuousLinearMap.id ℂ X + E).IsFredholm := by
  let I := ContinuousLinearMap.id ℂ X
  have fI : I.IsFredholm := (ContinuousLinearEquiv.refl ℂ X).isFredholm
  obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp fI.eventually_nhds
  obtain ⟨F,fF,dev⟩ := approx d hd
  have h : (I+(E-F)).IsFredholm := near (by
    change dist (I+(E-F)) I < d
    simpa [dist_eq_norm] using dev)
  convert h.add_hasFiniteRange fF using 1
  abel

/-- Smooth data in a patched d-bar problem are attainable exactly when all
continuous annihilating functionals vanish. A right parametrix on smooth data
and a smoothing, norm-approximable error suffice; closed range for smooth data
is proved from the finite-dimensional Banach cokernel. -/
theorem spinSmoothFredholm_solvability (D M : Submodule ℂ X) (rangeSm : M ≤ D)
    (E : X →L[ℂ] X) (smoothError : ∀ x,E x ∈ D)
    (patched : ∀ x∈D, x+E x∈M)
    (approx : ∀ eps : ℝ,0<eps → ∃ F : X →L[ℂ] X,F.toLinearMap.HasFiniteRange ∧ ‖E-F‖<eps)
    (x : X) (sx : x∈D) :
    x∈M ↔ ∀ l : X →L[ℂ] ℂ,(∀ y∈M,l y = 0) → l x=0 := by
  constructor
  · exact fun xm l h=>h _ xm
  · intro vanish
    let T := ContinuousLinearMap.id ℂ X + E
    let R := T.range
    let V := R ⊔ M
    have fr := spinFredholm_of_approximable_error E approx
    have : FiniteDimensional ℂ (X ⧸ R) := fr.finite_coker
    have closed : IsClosed (V : Set X) :=
      Submodule.isClosed_mono_of_finiteDimensional_quotient fr.isClosed_range (le_sup_left (b:=M))
    have : Fact (IsClosed (V : Set X)) := ⟨closed⟩
    have mem : x∈V := by
      by_contra outside
      have nq : V.mkQ x ≠ 0 := fun eq=>outside ((Submodule.Quotient.mk_eq_zero V).mp eq)
      obtain ⟨ell,_,ev⟩ := exists_dual_vector ℂ (V.mkQ x) (norm_ne_zero_iff.mpr nq)
      have zero := vanish (ell.comp V.mkQL) (fun y hy=>by
        have z : V.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero V).mpr (le_sup_right (a:=R) hy)
        change ell (V.mkQ y) = 0
        rw [z,map_zero])
      change ell (V.mkQ x) = 0 at zero
      exact (norm_ne_zero_iff.mpr nq) (by simpa using congrArg Complex.re (ev.symm.trans zero))
    obtain ⟨r,⟨z,rfl⟩,m,hm,sum⟩ := Submodule.mem_sup.mp mem
    have eq : (z+E z)+m=x := sum
    have dz : z∈D := by
      have h := D.sub_mem (D.sub_mem sx (rangeSm hm)) (smoothError z)
      rwa [← eq,add_sub_cancel_right,add_sub_cancel_right] at h
    exact eq ▸ M.add_mem (patched z dz) hm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFredholm_of_approximable_error
#print axioms TwoAxisHelicoid.Paper.spinSmoothFredholm_solvability
