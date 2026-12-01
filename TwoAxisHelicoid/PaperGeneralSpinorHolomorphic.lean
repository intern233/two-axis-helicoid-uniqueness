import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicSquare
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Holomorphy and nontriviality of the actual spinor pair over any
Riemann surface. The quadratic expression is literally Definition8.1(6);
no multiplier coordinates or selected torus are involved. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (μ : ∀ b,E b → SurfaceCanonicalFiber b)

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem cotangentPairForm_square_components (b : Y) (S : Fin 2 → E b) :
    μ b (S 0)=(1/2:ℂ) • (cotangentPairForm E μ b S 0-I • cotangentPairForm E μ b S 1) ∧
    μ b (S 1)=(-1/2:ℂ) • (cotangentPairForm E μ b S 0+I • cotangentPairForm E μ b S 1) := by
  constructor
  · apply complex_covector_eq_of_unit
    change (show ℂ →L[ℂ] ℂ from μ b (S 0)) 1=(1/2:ℂ)*
      ((show ℂ →L[ℂ] ℂ from μ b (S 0)) 1-(show ℂ →L[ℂ] ℂ from μ b (S 1)) 1-
        I*(I*((show ℂ →L[ℂ] ℂ from μ b (S 0)) 1+(show ℂ →L[ℂ] ℂ from μ b (S 1)) 1)))
    rw [← mul_assoc I I,I_mul_I]
    ring
  · apply complex_covector_eq_of_unit
    change (show ℂ →L[ℂ] ℂ from μ b (S 1)) 1=(-1/2:ℂ)*
      ((show ℂ →L[ℂ] ℂ from μ b (S 0)) 1-(show ℂ →L[ℂ] ℂ from μ b (S 1)) 1+
        I*(I*((show ℂ →L[ℂ] ℂ from μ b (S 0)) 1+(show ℂ →L[ℂ] ℂ from μ b (S 1)) 1)))
    rw [← mul_assoc I I,I_mul_I]
    ring

variable (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
    (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : SurfaceCotangentTotal (Y:=Y))))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

include hμ hhom hsurj in
theorem cotangent_spin_pair_holomorphic
    (S : Fin 2 → ∀ b,E b)
    (hS : ∀ i,Continuous (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (hPhi : ∀ j,ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun b => (⟨b,cotangentPairForm E μ b (fun i => S i b) j⟩ : SurfaceCotangentTotal (Y:=Y)))) :
    ∀ i,ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)) := by
  intro i b
  apply (surface_spin_section_holomorphic_iff_square E μ hμ hhom hsurj (S i) b
    (Eventually.of_forall fun _=>(hS i).continuousAt)).mpr
  have eq:=cotangentPairForm_square_components E μ
  fin_cases i
  · have hp := (contMDiff_const.smul_section
      ((hPhi 0).sub_section (contMDiff_const.smul_section (hPhi 1))) :
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun b => (⟨b,(1/2:ℂ) • (cotangentPairForm E μ b (fun i=>S i b) 0-
        I • cotangentPairForm E μ b (fun i=>S i b) 1)⟩ : SurfaceCotangentTotal (Y:=Y))))
    convert hp b using 1
    funext y
    exact congrArg (fun v : SurfaceCanonicalFiber y => (⟨y,v⟩ : SurfaceCotangentTotal (Y:=Y))) (eq y (fun i=>S i y)).1
  · have hp := (contMDiff_const.smul_section
      ((hPhi 0).add_section (contMDiff_const.smul_section (hPhi 1))) :
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun b => (⟨b,(-1/2:ℂ) • (cotangentPairForm E μ b (fun i=>S i b) 0+
        I • cotangentPairForm E μ b (fun i=>S i b) 1)⟩ : SurfaceCotangentTotal (Y:=Y))))
    convert hp b using 1
    funext y
    exact congrArg (fun v : SurfaceCanonicalFiber y => (⟨y,v⟩ : SurfaceCotangentTotal (Y:=Y))) (eq y (fun i=>S i y)).2

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem cotangent_spin_second_nonzero
    (S : Fin 2 → ∀ b,E b)
    (hn : (fun b=>cotangentPairForm E μ b (fun i=>S i b) 2)≠0) : S 1≠0 := by
  intro h
  apply hn
  funext b
  have hs : S 1 b=0:=congrFun h b
  simp [cotangentPairForm,hs]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cotangentPairForm_square_components
#print axioms TwoAxisHelicoid.Paper.cotangent_spin_pair_holomorphic
#print axioms TwoAxisHelicoid.Paper.cotangent_spin_second_nonzero
