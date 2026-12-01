import TwoAxisHelicoid.PaperIntegralChainGeometry

/-! Equal-endpoint plane paths give identical classes modulo actual singular
two-boundaries after every continuous map. This uses vanishing of the actual
plane H₁ rather than an assumed path/homology comparison theorem. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X]

def integralEdgeClass (σ : C(StdSimplex ℝ (Fin 2),X)) :
    (integralGeometricComplex X).opcycles 1 :=
  (integralGeometricComplex X).pOpcycles 1 (integralSimplexChain σ)

theorem integralEdgeClass_triangle (σ : C(StdSimplex ℝ (Fin 3),X)) :
    integralEdgeClass (σ.comp (singularSimplexFace 0))-
      integralEdgeClass (σ.comp (singularSimplexFace 1))+
      integralEdgeClass (σ.comp (singularSimplexFace 2))=0 := by
  have h := congrArg
    (fun f : (integralGeometricComplex X).X 2 ⟶ (integralGeometricComplex X).opcycles 1 =>
      f (integralSimplexChain σ)) ((integralGeometricComplex X).d_pOpcycles 2 1)
  change (integralGeometricComplex X).pOpcycles 1
    ((integralGeometricComplex X).d 2 1 (integralSimplexChain σ))=0 at h
  simpa only [integralSimplexChain_boundary_two,map_add,map_sub,integralEdgeClass] using h

theorem integral_plane_projected_edges_eq (f : C(ℂ,X))
    (σ τ : C(StdSimplex ℝ (Fin 2),ℂ))
    (h0 : σ (.single 0)=τ (.single 0)) (h1 : σ (.single 1)=τ (.single 1)) :
    integralEdgeClass (f.comp σ)=integralEdgeClass (f.comp τ) := by
  have hc : integralPlaneComplex.d 1 0 (integralSimplexChain σ-integralSimplexChain τ)=0 := by
    rw [map_sub,integralSimplexChain_boundary_one,integralSimplexChain_boundary_one,h0,h1,sub_self]
  obtain ⟨b,hb⟩ := integralPlane_cycle_bounds _ hc
  have hm := congrArg
    (fun g : integralPlaneComplex.X 2 ⟶ (integralGeometricComplex X).X 1 => g b)
      ((integralGeometricMap f).comm 2 1)
  change (integralGeometricComplex X).d 2 1 ((integralGeometricMap f).f 2 b)=
    (integralGeometricMap f).f 1 (integralPlaneComplex.d 2 1 b) at hm
  rw [hb,map_sub,integralSimplexChain_map,integralSimplexChain_map] at hm
  have hz := congrArg
    (fun g : (integralGeometricComplex X).X 2 ⟶ (integralGeometricComplex X).opcycles 1 =>
      g ((integralGeometricMap f).f 2 b)) ((integralGeometricComplex X).d_pOpcycles 2 1)
  change (integralGeometricComplex X).pOpcycles 1
    ((integralGeometricComplex X).d 2 1 ((integralGeometricMap f).f 2 b))=0 at hz
  rw [hm,map_sub] at hz
  exact sub_eq_zero.mp hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralEdgeClass_triangle
#print axioms TwoAxisHelicoid.Paper.integral_plane_projected_edges_eq
