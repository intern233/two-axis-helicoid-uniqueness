import TwoAxisHelicoid.AnalyticCatenoidScale
import TwoAxisHelicoid.CatenoidImmersion
import TwoAxisHelicoid.PositiveSquareRootAnalytic
import TwoAxisHelicoid.RegularGraphCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology
open scoped Topology ContDiff

noncomputable def catenoidSpatialRadius (P : Fin 3 → ℝ) : ℝ := ‖spatialGraphProjection 0 1 P‖

def CatenoidThinCone : Set (Fin 3 → ℝ) :=
  {P | 0<catenoidSpatialRadius P ∧ |P 2|<catenoidSpatialRadius P/10}

noncomputable def catenoidLeafScale (P : Fin 3 → ℝ) : ℝ :=
  catenoidScale (catenoidSpatialRadius P) (P 2)

theorem catenoidSpatialRadius_squared (P : Fin 3 → ℝ) :
    (catenoidSpatialRadius P)^2=(P 0)^2+(P 1)^2 := by
  rw [catenoidSpatialRadius,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change P 0*P 0+P 1*P 1=(P 0)^2+(P 1)^2
  ring

theorem catenoidSpatialRadius_analytic {P : Fin 3 → ℝ} (positive : 0<catenoidSpatialRadius P) :
    AnalyticAt ℝ catenoidSpatialRadius P := by
  let Q := fun p : Fin 3 → ℝ => (p 0)^2+(p 1)^2
  have aq : AnalyticAt ℝ Q P :=
    (((ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt P).pow 2).add
      (((ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt P).pow 2)
  have qpos : 0<Q P := by
    change 0<(P 0)^2+(P 1)^2
    rw [←catenoidSpatialRadius_squared]
    exact sq_pos_of_pos positive
  have equal : catenoidSpatialRadius=fun p => Real.sqrt (Q p) := by
    funext p
    change catenoidSpatialRadius p=Real.sqrt ((p 0)^2+(p 1)^2)
    rw [←catenoidSpatialRadius_squared,
      Real.sqrt_sq (show 0≤catenoidSpatialRadius p from norm_nonneg _)]
  rw [equal]
  exact (positive_square_root_analytic qpos).comp (f:=Q) aq

theorem catenoidThinCone_open : IsOpen CatenoidThinCone := by
  have cr : Continuous catenoidSpatialRadius := (spatialGraphProjection 0 1).continuous.norm
  exact (isOpen_lt continuous_const cr).inter
    (isOpen_lt ((continuous_apply 2).abs) (cr.div_const 10))

theorem catenoidLeafScale_analytic {P : Fin 3 → ℝ} (inside : P∈CatenoidThinCone) :
    AnalyticAt ℝ catenoidLeafScale P := by
  have ap := (catenoidSpatialRadius_analytic inside.1).prod
    ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt P)
  exact (catenoidScale_analytic inside.1 inside.2).comp
    (f:=fun p : Fin 3 → ℝ => (catenoidSpatialRadius p,p 2)) ap

/-- Every point in the thin cone lies on the actual catenoid with the
constructed scale, with the comparison parameter in a fixed band. -/
theorem catenoidThinCone_actual_leaf {P : Fin 3 → ℝ} (inside : P∈CatenoidThinCone) :
    0<catenoidLeafScale P ∧ ∃ z : ℂ, |z.re|<1/2 ∧ P=catenoidLeafScale P • standardCatenoid z := by
  let r := catenoidSpatialRadius P
  let a := catenoidLeafScale P
  let u := P 2/a
  let w := spatialGraphProjection 0 1 P
  let z : ℂ := (u:ℂ)+(Complex.arg w:ℂ)*I
  have data := catenoidScale_data inside.1 inside.2
  have positive : 0<a := (by have h : 0<r/3 := div_pos inside.1 (by norm_num); exact h.trans data.1)
  have ratio : |P 2/r|<1/10 := by
    rw [abs_div,abs_of_pos inside.1]
    apply (div_lt_iff₀ inside.1).mpr
    linarith [inside.2]
  have small : |u|<1/2 := by
    change |P 2/catenoidScale r (P 2)|<1/2
    rw [data.2.2.1]
    have h := (catenoidHeightInverse_spec ratio).1
    rw [abs_lt]
    constructor <;> linarith [h.1,h.2]
  have leaf : a*Real.cosh u=r := data.2.2.2
  have zr : z.re=u := by simp [z]
  have zi : z.im=Complex.arg w := by simp [z]
  refine ⟨positive,z,by rwa [zr],?_⟩
  rw [standardCatenoid_coordinates,zr,zi]
  ext j
  fin_cases j
  · change P 0=a*(Real.cosh u*Real.cos (Complex.arg w))
    rw [←mul_assoc,leaf]
    exact (Complex.norm_mul_cos_arg w).symm
  · change P 1=a*(Real.cosh u*Real.sin (Complex.arg w))
    rw [←mul_assoc,leaf]
    exact (Complex.norm_mul_sin_arg w).symm
  · change P 2=a*(P 2/a)
    field_simp [positive.ne']

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoidLeafScale_analytic
#print axioms TwoAxisHelicoid.catenoidThinCone_actual_leaf
