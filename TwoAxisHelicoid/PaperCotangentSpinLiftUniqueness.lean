import TwoAxisHelicoid.PaperSpinLiftUniqueness
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! The uniqueness of the induced spin line, with literal cotangent-valued
quadratic maps over any actual Riemann surface. Scalar coordinates are used
only inside the proof, not as spin-structure hypotheses. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology Manifold
set_option maxHeartbeats 2400000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (E F : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]

abbrev SurfaceCanonicalFiber (b : Y) := TangentSpace 𝓘(ℂ) b →L[ℂ] ℂ

variable (μ : ∀ b,E b → SurfaceCanonicalFiber b) (ν : ∀ b,F b → SurfaceCanonicalFiber b)

def cotangentPairForm (b : Y) (S : Fin 2 → E b) : Fin 3 → SurfaceCanonicalFiber b :=
  ![μ b (S 0)-μ b (S 1),I • (μ b (S 0)+μ b (S 1)),
    (1/2:ℂ) • (μ b (S 0+S 1)-μ b (S 0-S 1))]

omit [ChartedSpace ℂ Y] in
theorem complex_covector_eq_of_unit {f g : ℂ →L[ℂ] ℂ} (h : f 1=g 1) : f=g := by
  apply ContinuousLinearMap.ext
  intro z
  have hf : f z=z*f 1 := by simpa using f.map_smul z 1
  have hg : g z=z*g 1 := by simpa using g.map_smul z 1
  rw [hf,hg,h]

variable (hμhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hμsurj : ∀ b,Function.Surjective (μ b))
  (hνhom : ∀ b (a : ℂ) (v : F b),ν b (a • v)=a^2 • ν b v)

include hμhom hμsurj hνhom in
theorem cotangent_spin_lift_line_isomorphism
    (S : Fin 2 → ∀ b,E b) (T : Fin 2 → ∀ b,F b)
    (hS : ∀ i,Continuous (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (hT : ∀ i,Continuous (fun b => (⟨b,T i b⟩ : Bundle.TotalSpace ℂ F)))
    (hn : ∀ b,cotangentPairForm E μ b (fun i => S i b)≠0)
    (he : ∀ b,cotangentPairForm E μ b (fun i => S i b)=cotangentPairForm F ν b (fun i => T i b)) :
    ∃ K : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      ∀ b,∃ k : E b ≃ₗ[ℂ] F b,(∀ v,K ⟨b,v⟩=⟨b,k v⟩) ∧
        (∀ i,k (S i b)=T i b) ∧ ∀ v,ν b (k v)=μ b v := by
  let Q : Bundle.TotalSpace ℂ E → ℂ := fun v => (show ℂ →L[ℂ] ℂ from μ v.1 v.2) 1
  let P : Bundle.TotalSpace ℂ F → ℂ := fun v => (show ℂ →L[ℂ] ℂ from ν v.1 v.2) 1
  have qhom : ∀ b (a : ℂ) (v : E b),Q ⟨b,a • v⟩=a^2*Q ⟨b,v⟩ := by
    intro b a v
    change (show ℂ →L[ℂ] ℂ from μ b (a • v)) 1=_
    rw [hμhom]
    rfl
  have phom : ∀ b (a : ℂ) (v : F b),P ⟨b,a • v⟩=a^2*P ⟨b,v⟩ := by
    intro b a v
    change (show ℂ →L[ℂ] ℂ from ν b (a • v)) 1=_
    rw [hνhom]
    rfl
  have qsurj : ∀ b,Function.Surjective (fun v : E b => Q ⟨b,v⟩) := by
    intro b c
    obtain ⟨v,hv⟩ := hμsurj b (c • ContinuousLinearMap.id ℂ ℂ)
    refine ⟨v,?_⟩
    change (show ℂ →L[ℂ] ℂ from μ b v) 1=c
    rw [hv]
    simp
  have form (b : Y) : quadraticPairForm E Q b (fun i => S i b)=
      fun j => (show ℂ →L[ℂ] ℂ from cotangentPairForm E μ b (fun i => S i b) j) 1 := by
    ext j
    fin_cases j <;> rfl
  have form' (b : Y) : quadraticPairForm F P b (fun i => T i b)=
      fun j => (show ℂ →L[ℂ] ℂ from cotangentPairForm F ν b (fun i => T i b) j) 1 := by
    ext j
    fin_cases j <;> rfl
  have nonzero (b : Y) : quadraticPairForm E Q b (fun i => S i b)≠0 := by
    intro hz
    apply hn b
    funext j
    apply complex_covector_eq_of_unit
    exact congrFun ((form b).symm.trans hz) j
  have eq (b : Y) : quadraticPairForm E Q b (fun i => S i b)=quadraticPairForm F P b (fun i => T i b) := by
    rw [form,form',he]
  obtain ⟨K,hK,hKP⟩ := spin_lift_line_isomorphism E F Q qhom qsurj P phom S T hS hT nonzero eq
  refine ⟨K,fun b => ?_⟩
  obtain ⟨k,hk,hs⟩ := hK b
  refine ⟨k,hk,hs,fun v => ?_⟩
  apply complex_covector_eq_of_unit
  have h := hKP ⟨b,v⟩
  rw [hk] at h
  exact h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cotangent_spin_lift_line_isomorphism
