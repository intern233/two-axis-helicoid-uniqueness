import TwoAxisHelicoid.PaperSingularAffineEdges

/-! The lattice-valued straight-loop map and the actual singular-edge
vertex correction. Every identity is in the genuine singular chain quotient. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1400000
attribute [local instance] ConvexSpace.ofModule

variable (L : PeriodPair)

def torusProjectionContinuous : C(ℂ,PeriodTorus L) :=
  ⟨periodTorusProjection L,QuotientAddGroup.continuous_mk⟩

theorem affineSingularEdge_apply_weights (z w : ℂ) (s : StdSimplex ℝ (Fin 2)) :
    affineSingularEdge z w s=s.weights 0 • z+s.weights 1 • w := by
  simp [affineSingularEdge,affineSingularSimplex_apply,iConvexComb_eq_sum,
    Finsupp.sum_fintype]

theorem affineSingularEdge_add (z w a : ℂ) (s : StdSimplex ℝ (Fin 2)) :
    affineSingularEdge (z+a) (w+a) s=affineSingularEdge z w s+a := by
  rw [affineSingularEdge_apply_weights,affineSingularEdge_apply_weights,smul_add,smul_add]
  calc
    s.weights 0 • z+s.weights 0 • a+(s.weights 1 • w+s.weights 1 • a)=
      s.weights 0 • z+s.weights 1 • w+(s.weights 0+s.weights 1) • a := by rw [add_smul]; abel
    _=_ := by rw [s.total_fin_two,one_smul]

theorem torusStraightEdge_shift (z w : ℂ) (ν : L.lattice) :
    projectedAffineEdgeClass (torusProjectionContinuous L) (z+ν.1) (w+ν.1)=
      projectedAffineEdgeClass (torusProjectionContinuous L) z w := by
  apply congrArg singularEdgeClass
  ext s
  change periodTorusProjection L (affineSingularEdge (z+ν.1) (w+ν.1) s)=
    periodTorusProjection L (affineSingularEdge z w s)
  rw [affineSingularEdge_add,periodTorusProjection_add_lattice L _ _ ν.2]

/-- Lattice displacement gives an additive actual singular loop class
in the cokernel of the singular boundary d₂. -/
def torusLatticeEdge : L.lattice →+ (torusSingularComplex L).opcycles 1 where
  toFun ν := projectedAffineEdgeClass (torusProjectionContinuous L) 0 ν.1
  map_zero' := projectedAffineEdgeClass_refl _ _
  map_add' ν η := by
    change projectedAffineEdgeClass (torusProjectionContinuous L) 0 (ν.1+η.1)=_
    rw [projectedAffineEdgeClass_add _ 0 ν.1 (ν.1+η.1)]
    congr 1
    simpa only [zero_add,add_zero,add_comm] using torusStraightEdge_shift L 0 η.1 ν

theorem torusLatticeEdge_coordinates (ν : L.lattice) :
    torusLatticeEdge L ν=
      latticeCharacterFromPair L (1,0) ν • torusLatticeEdge L (periodGeneratorPeriod L 0)+
      latticeCharacterFromPair L (0,1) ν • torusLatticeEdge L (periodGeneratorPeriod L 1) := by
  have hv : ν=(L.latticeEquivProd ν).1 • periodGeneratorPeriod L 0+
      (L.latticeEquivProd ν).2 • periodGeneratorPeriod L 1 := by
    apply L.latticeEquivProd.injective
    simp [periodGeneratorPeriod]
  have h := congrArg (torusLatticeEdge L) hv
  rw [map_add,map_zsmul,map_zsmul] at h
  simpa [latticeCharacterFromPair,Int.cast_smul_eq_zsmul] using h

def torusSingularVertexEdge (x : PeriodTorus L) :=
  projectedAffineEdgeClass (torusProjectionContinuous L) 0 (torusVertexLift L x)

def singularEndpointDisplacement (σ : C(StdSimplex ℝ (Fin 2),PeriodTorus L)) : L.lattice :=
  torusLiftCorrection L (torusSimplexLift L σ (.single 1))
    (congrFun (torusSimplexLift_proj L σ) (.single 1))

theorem singularEdgeClass_decomposition (σ : C(StdSimplex ℝ (Fin 2),PeriodTorus L)) :
    singularEdgeClass σ=torusLatticeEdge L (singularEndpointDisplacement L σ)+
      torusSingularVertexEdge L (σ (.single 1))-torusSingularVertexEdge L (σ (.single 0)) := by
  let F := torusSimplexLift L σ
  let ν := singularEndpointDisplacement L σ
  have hF : (torusProjectionContinuous L).comp F=σ :=
    ContinuousMap.ext (congrFun (torusSimplexLift_proj L σ))
  have h0 : F (.single 0)=torusVertexLift L (σ (.single 0)) := torusSimplexLift_initial L σ
  have h1 : F (.single 1)=torusVertexLift L (σ (.single 1))+ν.1 := by
    dsimp [ν,singularEndpointDisplacement,torusLiftCorrection,F]
    ring
  have hs : singularEdgeClass σ=
      projectedAffineEdgeClass (torusProjectionContinuous L) (F (.single 0)) (F (.single 1)) := by
    rw [← hF]
    exact singularEdgeClass_eq_straight (torusProjectionContinuous L) F
  rw [hs]
  have hd := projectedAffineEdgeClass_add (torusProjectionContinuous L) 0 (F (.single 0)) (F (.single 1))
  have ht := torusStraightEdge_shift L 0 (torusVertexLift L (σ (.single 1))) ν
  have htotal : projectedAffineEdgeClass (torusProjectionContinuous L) 0 (F (.single 1))=
      torusLatticeEdge L ν+torusSingularVertexEdge L (σ (.single 1)) := by
    rw [h1,projectedAffineEdgeClass_add _ 0 ν.1]
    simpa only [zero_add,torusLatticeEdge,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      torusSingularVertexEdge] using congrArg
        (fun b => projectedAffineEdgeClass (torusProjectionContinuous L) 0 ν.1+b) ht
  rw [htotal,h0] at hd
  change torusLatticeEdge L ν+torusSingularVertexEdge L (σ (.single 1))=
    torusSingularVertexEdge L (σ (.single 0))+
      projectedAffineEdgeClass (torusProjectionContinuous L)
        (torusVertexLift L (σ (.single 0))) (F (.single 1)) at hd
  rw [h0]
  rw [hd]
  abel

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusLatticeEdge
#print axioms TwoAxisHelicoid.Paper.torusLatticeEdge_coordinates
#print axioms TwoAxisHelicoid.Paper.singularEdgeClass_decomposition
