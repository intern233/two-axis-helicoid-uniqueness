import TwoAxisHelicoid.PaperTheActualGaussNormalHasUniformSmallHorizontalPartInEachMultigraphFrame
import TwoAxisHelicoid.ThinSlabUTSBasics
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Function Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Euclidean base projection in the actual orthogonal frame of a graph. -/
def graphFrameHorizontal (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(x:E3):ℂ:=
  ⟨T (surfaceCartesianEquiv x) 0,T (surfaceCartesianEquiv x) 1⟩

theorem graphFrameHorizontal_norm_identity (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v)(x:E3):
    ‖graphFrameHorizontal T x‖^2+(T (surfaceCartesianEquiv x) 2)^2=‖x‖^2:=by
  let y:=T (surfaceCartesianEquiv x)
  have normy:‖coordinateToEuclidean y‖=‖x‖:=(orthogonal_coord_norm_eq orth _).trans (congrArg norm (surfaceEuclidean_toCartesian x))
  have eq:=EuclideanSpace.real_norm_sq_eq (coordinateToEuclidean y)
  rw [normy,Fin.sum_univ_three] at eq
  rw [Complex.sq_norm,Complex.normSq_apply]
  change y 0*y 0+y 1*y 1+y 2^2=‖x‖^2
  change ‖x‖^2=y 0^2+y 1^2+y 2^2 at eq
  nlinarith only [eq]

theorem graphFrameHorizontal_unoriented_near (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v){x m:E3}{σ ε:ℝ}
    (cap:‖graphFrameHorizontal T x‖≤σ)(near:‖x-m‖≤ε ∨ ‖x+m‖≤ε):
    ‖graphFrameHorizontal T m‖≤σ+ε:=by
  have bound(y:E3):‖graphFrameHorizontal T y‖≤‖y‖:=by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [graphFrameHorizontal_norm_identity T orth y,sq_nonneg (T (surfaceCartesianEquiv y) 2)]
  have sub(v u:E3):graphFrameHorizontal T (v-u)=graphFrameHorizontal T v-graphFrameHorizontal T u:=by
    apply Complex.ext <;> simp [graphFrameHorizontal]
  have neg(v:E3):graphFrameHorizontal T (-v)= -graphFrameHorizontal T v:=by
    apply Complex.ext <;> simp [graphFrameHorizontal]
  have one(v:E3)(n:‖x-v‖≤ε):‖graphFrameHorizontal T v‖≤σ+ε:=by
    have d:=bound (x-v)
    rw [sub] at d
    linarith only [norm_sub_norm_le (graphFrameHorizontal T v) (graphFrameHorizontal T x),
      norm_sub_rev (graphFrameHorizontal T v) (graphFrameHorizontal T x),cap,d,n]
  rcases near with left|right
  · exact one m left
  · have h:=one (-m) (by simpa only [sub_neg_eq_add] using right)
    simpa only [neg,norm_neg] using h

theorem graphFrameHorizontal_unit_sine (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v){m:E3}(unit:‖m‖=1):
    Real.sqrt (1-(T.symm ![0,0,1] ⬝ᵥ surfaceCartesianEquiv m)^2)=‖graphFrameHorizontal T m‖:=by
  have e:=orth (T.symm ![0,0,1]) (surfaceCartesianEquiv m)
  rw [T.apply_symm_apply] at e
  have k:T.symm ![0,0,1] ⬝ᵥ surfaceCartesianEquiv m=T (surfaceCartesianEquiv m) 2:=by
    rw [←e];simp [dotProduct,Fin.sum_univ_three]
  have id:=graphFrameHorizontal_norm_identity T orth m
  rw [unit,one_pow] at id
  rw [k,show 1-(T (surfaceCartesianEquiv m) 2)^2=‖graphFrameHorizontal T m‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.graphFrameHorizontal_norm_identity
#print axioms TwoAxisHelicoid.Paper.graphFrameHorizontal_unoriented_near
#print axioms TwoAxisHelicoid.Paper.graphFrameHorizontal_unit_sine
