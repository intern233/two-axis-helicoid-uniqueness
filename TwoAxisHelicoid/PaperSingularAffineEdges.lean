import TwoAxisHelicoid.PaperSingularPathComparison
import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology

/-! Straight singular edges and genuine affine triangles. Relations between
edge classes are consequences of actual two-simplex boundaries. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000
attribute [local instance] ConvexSpace.ofModule

def affineSingularSimplex {n : ℕ} (v : Fin (n+1) → ℂ) :
    C(StdSimplex ℝ (Fin (n+1)),ℂ) :=
  ⟨StdSimplex.affineMapMk (R:=ℝ) v,StdSimplex.continuous_of_affineMap _⟩

@[simp] theorem affineSingularSimplex_apply {n : ℕ} (v : Fin (n+1) → ℂ)
    (s : StdSimplex ℝ (Fin (n+1))) : affineSingularSimplex v s=s.iConvexComb v := rfl

@[simp] theorem affineSingularSimplex_vertex {n : ℕ} (v : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    affineSingularSimplex v (.single j)=v j := by simp

theorem affineSingularSimplex_face {n : ℕ} (v : Fin (n+2) → ℂ) (i : Fin (n+2)) :
    (affineSingularSimplex v).comp (singularSimplexFace i)=
      affineSingularSimplex (fun j => v (i.succAbove j)) := by
  ext s
  exact iConvexComb_map s i.succAbove v

def affineSingularEdge (z w : ℂ) : C(StdSimplex ℝ (Fin 2),ℂ) := affineSingularSimplex ![z,w]

@[simp] theorem affineSingularEdge_zero (z w : ℂ) : affineSingularEdge z w (.single 0)=z := by
  simp [affineSingularEdge]

@[simp] theorem affineSingularEdge_one (z w : ℂ) : affineSingularEdge z w (.single 1)=w := by
  simp [affineSingularEdge]

theorem affineSingularTriangle_face_zero (z w u : ℂ) :
    (affineSingularSimplex ![z,w,u]).comp (singularSimplexFace 0)=affineSingularEdge w u := by
  rw [affineSingularSimplex_face]
  congr 1

theorem affineSingularTriangle_face_one (z w u : ℂ) :
    (affineSingularSimplex ![z,w,u]).comp (singularSimplexFace 1)=affineSingularEdge z u := by
  rw [affineSingularSimplex_face]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem affineSingularTriangle_face_two (z w u : ℂ) :
    (affineSingularSimplex ![z,w,u]).comp (singularSimplexFace 2)=affineSingularEdge z w := by
  rw [affineSingularSimplex_face]
  congr 1
  funext j
  fin_cases j <;> rfl

variable {X : Type} [TopologicalSpace X]

def projectedAffineEdgeClass (f : C(ℂ,X)) (z w : ℂ) :=
  singularEdgeClass (f.comp (affineSingularEdge z w))

theorem projectedAffineEdgeClass_add (f : C(ℂ,X)) (z w u : ℂ) :
    projectedAffineEdgeClass f z u=projectedAffineEdgeClass f z w+projectedAffineEdgeClass f w u := by
  have h := singularEdgeClass_triangle (f.comp (affineSingularSimplex ![z,w,u]))
  simp only [ContinuousMap.comp_assoc,affineSingularTriangle_face_zero,
    affineSingularTriangle_face_one,affineSingularTriangle_face_two] at h
  change projectedAffineEdgeClass f w u-projectedAffineEdgeClass f z u+
    projectedAffineEdgeClass f z w=0 at h
  apply sub_eq_zero.mp
  calc
    projectedAffineEdgeClass f z u-(projectedAffineEdgeClass f z w+projectedAffineEdgeClass f w u)=
      -(projectedAffineEdgeClass f w u-projectedAffineEdgeClass f z u+projectedAffineEdgeClass f z w) := by abel
    _=0 := by rw [h,neg_zero]

theorem projectedAffineEdgeClass_refl (f : C(ℂ,X)) (z : ℂ) : projectedAffineEdgeClass f z z=0 := by
  have h := projectedAffineEdgeClass_add f z z z
  exact (add_left_cancel (by simpa using h.symm :
    projectedAffineEdgeClass f z z+projectedAffineEdgeClass f z z=
      projectedAffineEdgeClass f z z+0))

/-- Every actual projected plane edge equals the straight edge with the
same endpoints modulo genuine singular two-boundaries. -/
theorem singularEdgeClass_eq_straight (f : C(ℂ,X)) (σ : C(StdSimplex ℝ (Fin 2),ℂ)) :
    singularEdgeClass (f.comp σ)=projectedAffineEdgeClass f (σ (.single 0)) (σ (.single 1)) :=
  plane_projected_edges_eq f σ (affineSingularEdge (σ (.single 0)) (σ (.single 1)))
    (by simp) (by simp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.projectedAffineEdgeClass_add
#print axioms TwoAxisHelicoid.Paper.singularEdgeClass_eq_straight
