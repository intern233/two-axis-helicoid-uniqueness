import TwoAxisHelicoid.PaperSingularSimplexLifts
import TwoAxisHelicoid.TorusSignCharacter

/-! Characters evaluated on genuine singular one-simplices. The endpoint
corrections use arbitrary vertex lifts, but the value is proved independent
of the continuous lift. On actual two-simplices the coboundary vanishes. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity
open scoped Topology
set_option maxHeartbeats 1000000

variable (L : PeriodPair)

def torusVertexLift (x : PeriodTorus L) : ℂ :=
  ((Quotient.mk_surjective : Function.Surjective (periodTorusProjection L)) x).choose

@[simp] theorem torusVertexLift_proj (x : PeriodTorus L) :
    periodTorusProjection L (torusVertexLift L x)=x :=
  ((Quotient.mk_surjective : Function.Surjective (periodTorusProjection L)) x).choose_spec

def torusSimplexLift {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n+1)),PeriodTorus L)) :
    C(StdSimplex ℝ (Fin (n+1)),ℂ) :=
  (torus_singular_simplex_lift L n σ (.single 0) (torusVertexLift L (σ (.single 0)))
    (torusVertexLift_proj L _)).exists.choose

theorem torusSimplexLift_initial {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n+1)),PeriodTorus L)) :
    torusSimplexLift L σ (.single 0)=torusVertexLift L (σ (.single 0)) :=
  (torus_singular_simplex_lift L n σ (.single 0) (torusVertexLift L (σ (.single 0)))
    (torusVertexLift_proj L _)).exists.choose_spec.1

theorem torusSimplexLift_proj {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n+1)),PeriodTorus L)) :
    periodTorusProjection L ∘ torusSimplexLift L σ=σ :=
  (torus_singular_simplex_lift L n σ (.single 0) (torusVertexLift L (σ (.single 0)))
    (torusVertexLift_proj L _)).exists.choose_spec.2

def torusLiftCorrection {x : PeriodTorus L} (z : ℂ) (hz : periodTorusProjection L z=x) : L.lattice :=
  ⟨z-torusVertexLift L x,(periodTorusProjection_eq_iff L _ _).mp ((torusVertexLift_proj L x).trans hz.symm)⟩

def singularCharacter (χ : L.lattice →+ ZMod 2)
    (σ : C(StdSimplex ℝ (Fin 2),PeriodTorus L)) : ZMod 2 :=
  χ (torusLiftCorrection L (torusSimplexLift L σ (.single 1))
    (congrFun (torusSimplexLift_proj L σ) (.single 1)))

/-- The character cochain can be computed from any continuous plane lift.
The correction at each endpoint is the lattice difference from its fixed
vertex representative. -/
theorem singularCharacter_eq_lift (χ : L.lattice →+ ZMod 2)
    (σ : C(StdSimplex ℝ (Fin 2),PeriodTorus L))
    (F : C(StdSimplex ℝ (Fin 2),ℂ)) (hF : periodTorusProjection L ∘ F=σ) :
    singularCharacter L χ σ=
      χ (torusLiftCorrection L (F (.single 1)) (congrFun hF (.single 1)))-
      χ (torusLiftCorrection L (F (.single 0)) (congrFun hF (.single 0))) := by
  let v : ℂ := torusVertexLift L (σ (.single 0))-F (.single 0)
  have hv : v∈L.lattice :=
    (periodTorusProjection_eq_iff L _ _).mp
      ((congrFun hF (.single 0)).trans (torusVertexLift_proj L _).symm)
  have heq : torusSimplexLift L σ=fun x => F x+v :=
    (periodTorusProjection_isCoveringMap L).eq_of_comp_eq
      (torusSimplexLift L σ).continuous (F.continuous.add continuous_const) (by
        funext x
        rw [Function.comp_apply,Function.comp_apply,periodTorusProjection_add_lattice L _ _ hv]
        exact (congrFun (torusSimplexLift_proj L σ) x).trans (congrFun hF x).symm)
      (.single 0) (by rw [torusSimplexLift_initial]; dsimp [v]; ring)
  unfold singularCharacter
  rw [← map_sub]
  congr 1
  apply Subtype.ext
  change torusSimplexLift L σ (.single 1)-torusVertexLift L (σ (.single 1))=
    (F (.single 1)-torusVertexLift L (σ (.single 1)))-
      (F (.single 0)-torusVertexLift L (σ (.single 0)))
  rw [congrFun heq (.single 1)]
  dsimp [v]
  ring


def singularSimplexFace {n : ℕ} (i : Fin (n+2)) :
    C(StdSimplex ℝ (Fin (n+1)),StdSimplex ℝ (Fin (n+2))) :=
  ⟨StdSimplex.map i.succAbove,StdSimplex.continuous_map ℝ i.succAbove⟩

/-- The alternating sum on the three actual boundary edges of every
continuous singular triangle is zero. -/
theorem singularCharacter_triangle (χ : L.lattice →+ ZMod 2)
    (σ : C(StdSimplex ℝ (Fin 3),PeriodTorus L)) :
    singularCharacter L χ (σ.comp (singularSimplexFace 0))-
      singularCharacter L χ (σ.comp (singularSimplexFace 1))+
      singularCharacter L χ (σ.comp (singularSimplexFace 2))=0 := by
  let F := torusSimplexLift L σ
  have hF := torusSimplexLift_proj L σ
  let c (j : Fin 3) := χ (torusLiftCorrection L (F (.single j)) (congrFun hF (.single j)))
  have edge (i : Fin 3) : singularCharacter L χ (σ.comp (singularSimplexFace i))=
      c (i.succAbove 1)-c (i.succAbove 0) := by
    have h := singularCharacter_eq_lift L χ (σ.comp (singularSimplexFace i))
      (F.comp (singularSimplexFace i)) (by
        funext x
        exact congrFun hF (singularSimplexFace i x))
    simpa only [singularSimplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      StdSimplex.map_single] using h
  rw [edge 0,edge 1,edge 2]
  norm_num [Fin.succAbove]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.singularCharacter_eq_lift
#print axioms TwoAxisHelicoid.Paper.singularCharacter_triangle
