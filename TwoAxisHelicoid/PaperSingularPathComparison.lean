import TwoAxisHelicoid.PaperSingularChainGeometry

/-! Equal-endpoint plane paths give identical classes modulo actual singular
two-boundaries after every continuous map. This uses vanishing of the actual
plane H₁ rather than an assumed path/homology comparison theorem. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X]

def singularEdgeClass (σ : C(StdSimplex ℝ (Fin 2),X)) :
    (geometricSingularComplex X).opcycles 1 :=
  (geometricSingularComplex X).pOpcycles 1 (geometricSimplexChain σ)

theorem singularEdgeClass_triangle (σ : C(StdSimplex ℝ (Fin 3),X)) :
    singularEdgeClass (σ.comp (singularSimplexFace 0))-
      singularEdgeClass (σ.comp (singularSimplexFace 1))+
      singularEdgeClass (σ.comp (singularSimplexFace 2))=0 := by
  have h := congrArg
    (fun f : (geometricSingularComplex X).X 2 ⟶ (geometricSingularComplex X).opcycles 1 =>
      f (geometricSimplexChain σ)) ((geometricSingularComplex X).d_pOpcycles 2 1)
  change (geometricSingularComplex X).pOpcycles 1
    ((geometricSingularComplex X).d 2 1 (geometricSimplexChain σ))=0 at h
  simpa only [geometricSimplexChain_boundary_two,map_add,map_sub,singularEdgeClass] using h

theorem plane_projected_edges_eq (f : C(ℂ,X))
    (σ τ : C(StdSimplex ℝ (Fin 2),ℂ))
    (h0 : σ (.single 0)=τ (.single 0)) (h1 : σ (.single 1)=τ (.single 1)) :
    singularEdgeClass (f.comp σ)=singularEdgeClass (f.comp τ) := by
  have hc : planeSingularComplex.d 1 0 (geometricSimplexChain σ-geometricSimplexChain τ)=0 := by
    rw [map_sub,geometricSimplexChain_boundary_one,geometricSimplexChain_boundary_one,h0,h1,sub_self]
  obtain ⟨b,hb⟩ := planeSingular_cycle_bounds _ hc
  have hm := congrArg
    (fun g : planeSingularComplex.X 2 ⟶ (geometricSingularComplex X).X 1 => g b)
      ((geometricSingularMap f).comm 2 1)
  change (geometricSingularComplex X).d 2 1 ((geometricSingularMap f).f 2 b)=
    (geometricSingularMap f).f 1 (planeSingularComplex.d 2 1 b) at hm
  rw [hb,map_sub,geometricSimplexChain_map,geometricSimplexChain_map] at hm
  have hz := congrArg
    (fun g : (geometricSingularComplex X).X 2 ⟶ (geometricSingularComplex X).opcycles 1 =>
      g ((geometricSingularMap f).f 2 b)) ((geometricSingularComplex X).d_pOpcycles 2 1)
  change (geometricSingularComplex X).pOpcycles 1
    ((geometricSingularComplex X).d 2 1 ((geometricSingularMap f).f 2 b))=0 at hz
  rw [hm,map_sub] at hz
  exact sub_eq_zero.mp hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.singularEdgeClass_triangle
#print axioms TwoAxisHelicoid.Paper.plane_projected_edges_eq
