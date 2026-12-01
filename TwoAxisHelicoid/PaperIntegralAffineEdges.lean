import TwoAxisHelicoid.PaperIntegralPathComparison
import TwoAxisHelicoid.PaperSingularAffineEdges

/-! Integral affine-edge relations, derived from actual singular triangles. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X]

def integralProjectedAffineEdgeClass (f : C(ℂ,X)) (z w : ℂ) :=
  integralEdgeClass (f.comp (affineSingularEdge z w))

theorem integralProjectedAffineEdgeClass_add (f : C(ℂ,X)) (z w u : ℂ) :
    integralProjectedAffineEdgeClass f z u=integralProjectedAffineEdgeClass f z w+integralProjectedAffineEdgeClass f w u := by
  have h := integralEdgeClass_triangle (f.comp (affineSingularSimplex ![z,w,u]))
  simp only [ContinuousMap.comp_assoc,affineSingularTriangle_face_zero,
    affineSingularTriangle_face_one,affineSingularTriangle_face_two] at h
  change integralProjectedAffineEdgeClass f w u-integralProjectedAffineEdgeClass f z u+
    integralProjectedAffineEdgeClass f z w=0 at h
  apply sub_eq_zero.mp
  calc
    integralProjectedAffineEdgeClass f z u-(integralProjectedAffineEdgeClass f z w+integralProjectedAffineEdgeClass f w u)=
      -(integralProjectedAffineEdgeClass f w u-integralProjectedAffineEdgeClass f z u+integralProjectedAffineEdgeClass f z w) := by abel
    _=0 := by rw [h,neg_zero]

theorem integralProjectedAffineEdgeClass_refl (f : C(ℂ,X)) (z : ℂ) : integralProjectedAffineEdgeClass f z z=0 := by
  have h := integralProjectedAffineEdgeClass_add f z z z
  exact (add_left_cancel (by simpa using h.symm :
    integralProjectedAffineEdgeClass f z z+integralProjectedAffineEdgeClass f z z=
      integralProjectedAffineEdgeClass f z z+0))

/-- Every actual projected plane edge equals the straight edge with the
same endpoints modulo genuine singular two-boundaries. -/
theorem integralEdgeClass_eq_straight (f : C(ℂ,X)) (σ : C(StdSimplex ℝ (Fin 2),ℂ)) :
    integralEdgeClass (f.comp σ)=integralProjectedAffineEdgeClass f (σ (.single 0)) (σ (.single 1)) :=
  integral_plane_projected_edges_eq f σ (affineSingularEdge (σ (.single 0)) (σ (.single 1)))
    (by simp) (by simp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralProjectedAffineEdgeClass_add
#print axioms TwoAxisHelicoid.Paper.integralEdgeClass_eq_straight
