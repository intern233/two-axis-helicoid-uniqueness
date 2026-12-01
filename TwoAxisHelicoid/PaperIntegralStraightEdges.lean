import TwoAxisHelicoid.PaperIntegralAffineEdges
import TwoAxisHelicoid.PaperIntegralHomologyCharacter
import TwoAxisHelicoid.PaperTorusSingularStraightEdges

/-! Integer lattice loops and the actual integral singular-edge decomposition. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1400000

variable (L : PeriodPair)

theorem integralTorusStraightEdge_shift (z w : ℂ) (ν : L.lattice) :
    integralProjectedAffineEdgeClass (torusProjectionContinuous L) (z+ν.1) (w+ν.1)=
      integralProjectedAffineEdgeClass (torusProjectionContinuous L) z w := by
  apply congrArg integralEdgeClass
  ext s
  change periodTorusProjection L (affineSingularEdge (z+ν.1) (w+ν.1) s)=
    periodTorusProjection L (affineSingularEdge z w s)
  rw [affineSingularEdge_add,periodTorusProjection_add_lattice L _ _ ν.2]

/-- Lattice displacement gives an additive actual singular loop class
in the cokernel of the singular boundary d₂. -/
def integralTorusLatticeEdge : L.lattice →+ (integralTorusComplex L).opcycles 1 where
  toFun ν := integralProjectedAffineEdgeClass (torusProjectionContinuous L) 0 ν.1
  map_zero' := integralProjectedAffineEdgeClass_refl _ _
  map_add' ν η := by
    change integralProjectedAffineEdgeClass (torusProjectionContinuous L) 0 (ν.1+η.1)=_
    rw [integralProjectedAffineEdgeClass_add _ 0 ν.1 (ν.1+η.1)]
    congr 1
    simpa only [zero_add,add_zero,add_comm] using integralTorusStraightEdge_shift L 0 η.1 ν

def integralTorusVertexEdge (x : PeriodTorus L) :=
  integralProjectedAffineEdgeClass (torusProjectionContinuous L) 0 (torusVertexLift L x)

theorem integralEdgeClass_decomposition (σ : C(StdSimplex ℝ (Fin 2),PeriodTorus L)) :
    integralEdgeClass σ=integralTorusLatticeEdge L (integralSimplexDisplacement L σ)+
      integralTorusVertexEdge L (σ (.single 1))-integralTorusVertexEdge L (σ (.single 0)) := by
  let F := torusSimplexLift L σ
  let ν := integralSimplexDisplacement L σ
  have hF : (torusProjectionContinuous L).comp F=σ :=
    ContinuousMap.ext (congrFun (torusSimplexLift_proj L σ))
  have h0 : F (.single 0)=torusVertexLift L (σ (.single 0)) := torusSimplexLift_initial L σ
  have h1 : F (.single 1)=torusVertexLift L (σ (.single 1))+ν.1 := by
    dsimp [ν,integralSimplexDisplacement,torusLiftCorrection,F]
    ring
  have hs : integralEdgeClass σ=
      integralProjectedAffineEdgeClass (torusProjectionContinuous L) (F (.single 0)) (F (.single 1)) := by
    rw [← hF]
    exact integralEdgeClass_eq_straight (torusProjectionContinuous L) F
  rw [hs]
  have hd := integralProjectedAffineEdgeClass_add (torusProjectionContinuous L) 0 (F (.single 0)) (F (.single 1))
  have ht := integralTorusStraightEdge_shift L 0 (torusVertexLift L (σ (.single 1))) ν
  have htotal : integralProjectedAffineEdgeClass (torusProjectionContinuous L) 0 (F (.single 1))=
      integralTorusLatticeEdge L ν+integralTorusVertexEdge L (σ (.single 1)) := by
    rw [h1,integralProjectedAffineEdgeClass_add _ 0 ν.1]
    simpa only [zero_add,integralTorusLatticeEdge,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      integralTorusVertexEdge] using congrArg
        (fun b => integralProjectedAffineEdgeClass (torusProjectionContinuous L) 0 ν.1+b) ht
  rw [htotal,h0] at hd
  change integralTorusLatticeEdge L ν+integralTorusVertexEdge L (σ (.single 1))=
    integralTorusVertexEdge L (σ (.single 0))+
      integralProjectedAffineEdgeClass (torusProjectionContinuous L)
        (torusVertexLift L (σ (.single 0))) (F (.single 1)) at hd
  rw [h0]
  rw [hd]
  abel

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralTorusLatticeEdge
#print axioms TwoAxisHelicoid.Paper.integralEdgeClass_decomposition
