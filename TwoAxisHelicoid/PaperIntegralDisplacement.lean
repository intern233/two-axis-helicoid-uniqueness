import TwoAxisHelicoid.PaperSingularCharacter

/-! The genuine lattice-valued displacement cocycle of a singular simplex.
No reduction modulo two is made, so it records the integral period class. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity
open scoped Topology

variable (L : PeriodPair)

def integralSimplexDisplacement (σ : C(StdSimplex ℝ (Fin 2),PeriodTorus L)) : L.lattice :=
  torusLiftCorrection L (torusSimplexLift L σ (.single 1))
    (congrFun (torusSimplexLift_proj L σ) (.single 1))

theorem integralSimplexDisplacement_eq_lift
    (σ : C(StdSimplex ℝ (Fin 2),PeriodTorus L))
    (F : C(StdSimplex ℝ (Fin 2),ℂ)) (hF : periodTorusProjection L ∘ F=σ) :
    integralSimplexDisplacement L σ=
      torusLiftCorrection L (F (.single 1)) (congrFun hF (.single 1))-
      torusLiftCorrection L (F (.single 0)) (congrFun hF (.single 0)) := by
  let v : ℂ := torusVertexLift L (σ (.single 0))-F (.single 0)
  have hv : v∈L.lattice := (periodTorusProjection_eq_iff L _ _).mp
    ((congrFun hF (.single 0)).trans (torusVertexLift_proj L _).symm)
  have heq : torusSimplexLift L σ=fun x => F x+v :=
    (periodTorusProjection_isCoveringMap L).eq_of_comp_eq
      (torusSimplexLift L σ).continuous (F.continuous.add continuous_const) (by
        funext x
        rw [Function.comp_apply,Function.comp_apply,periodTorusProjection_add_lattice L _ _ hv]
        exact (congrFun (torusSimplexLift_proj L σ) x).trans (congrFun hF x).symm)
      (.single 0) (by rw [torusSimplexLift_initial]; dsimp [v]; ring)
  apply Subtype.ext
  change torusSimplexLift L σ (.single 1)-torusVertexLift L (σ (.single 1))=
    (F (.single 1)-torusVertexLift L (σ (.single 1)))-
      (F (.single 0)-torusVertexLift L (σ (.single 0)))
  rw [congrFun heq (.single 1)]
  dsimp [v]
  ring

theorem integralSimplexDisplacement_triangle
    (σ : C(StdSimplex ℝ (Fin 3),PeriodTorus L)) :
    integralSimplexDisplacement L (σ.comp (singularSimplexFace 0))-
      integralSimplexDisplacement L (σ.comp (singularSimplexFace 1))+
      integralSimplexDisplacement L (σ.comp (singularSimplexFace 2))=0 := by
  let F := torusSimplexLift L σ
  have hF := torusSimplexLift_proj L σ
  let c (j : Fin 3) := torusLiftCorrection L (F (.single j)) (congrFun hF (.single j))
  have edge (i : Fin 3) : integralSimplexDisplacement L (σ.comp (singularSimplexFace i))=
      c (i.succAbove 1)-c (i.succAbove 0) := by
    have h := integralSimplexDisplacement_eq_lift L (σ.comp (singularSimplexFace i))
      (F.comp (singularSimplexFace i)) (by
        funext x
        exact congrFun hF (singularSimplexFace i x))
    simpa only [singularSimplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      StdSimplex.map_single] using h
  rw [edge 0,edge 1,edge 2]
  norm_num [Fin.succAbove]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralSimplexDisplacement_eq_lift
#print axioms TwoAxisHelicoid.Paper.integralSimplexDisplacement_triangle
