import TwoAxisHelicoid.NormalGraphMinimalEquation
import TwoAxisHelicoid.HarmonicChartGreenIdentities

/-!
The divergence form of the minimal-graph equation with quadratic
coefficient bounds (CM I Lemma II.2.10 / CM II Lemma 2.4).

In the conformal normalization of a regular harmonic chart, with
`|A| = √(P/g)` (`P` the Jacobi potential density) and `|∇u| = √(|∇u|²/g)`,
smallness `|u||A| + |∇u| ≤ 1/100` gives, for a minimal normal graph,
the weak equation

`∫ ⟨(I+a)∇u,∇φ⟩ + (-P u + ⟨β,∇u⟩ + κ P u) φ = 0`

i.e. `Δu + P u = div(a∇u) + ⟨β,∇u⟩ + κ P u` weakly, with
`|a_ij| ≤ 3(|u||A| + |∇u|)`, `|κ| ≤ |u||A| + |∇u|` and
`|β_i| ≤ |A| |∇_flat u|`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory Matrix InnerProductSpace
open scoped Topology ContDiff

/-- The scale-free coefficient bounds behind the minimal-graph equation. -/
theorem normal_graph_normalized_bounds {x y q₁ q₂ t m : ℝ} (nonnegT : 0≤ t) (nonnegM : 0≤ m)
    (shape : x^2+y^2≤ t^2) (gradient : q₁^2+q₂^2≤ m^2) (small : t+m≤1/100) :
    let E := 1-2*x+(x^2+y^2)+q₁^2
    let F := -2*y+q₁*q₂
    let G := 1+2*x+(x^2+y^2)+q₂^2
    let D := Real.sqrt (E*G-F^2)
    9/10≤ D ∧ |G/D-1|≤3*(t+m) ∧ |F/D|≤3*(t+m) ∧ |E/D-1|≤3*(t+m) ∧
      |1-(1-(x^2+y^2))/D+(q₁^2+q₂^2)/(2*D)|≤ t+m := by
  intro E F G D
  have identity : E*G-F^2-1=-2*(x^2+y^2)+(x^2+y^2)^2+q₂^2*(1-2*x+(x^2+y^2))+
      q₁^2*(1+2*x+(x^2+y^2))+4*y*(q₁*q₂) := by
    simp only [E,F,G]
    ring
  have gDef : G-1=2*x+(x^2+y^2)+q₂^2 := by simp only [G]; ring
  have eDef : E-1=-(2*x)+(x^2+y^2)+q₁^2 := by simp only [E]; ring
  have fDef : F=-2*y+q₁*q₂ := rfl
  have dDef : D=Real.sqrt (E*G-F^2) := rfl
  clear_value E F G D
  set e := t+m with he
  have root (a b : ℝ) (hb : 0≤ b) (h : a^2≤ b^2) : |a|≤ b := by
    calc |a|=Real.sqrt (a^2) := (Real.sqrt_sq_eq_abs a).symm
      _≤ Real.sqrt (b^2) := Real.sqrt_le_sqrt h
      _=b := Real.sqrt_sq hb
  have eSmall : e≤1/100 := small
  have eNonneg : 0≤ e := by positivity
  have tE : t≤ e := by linarith
  have mE : m≤ e := by linarith
  have tSq : t^2≤ e^2 := pow_le_pow_left₀ nonnegT tE 2
  have mSq : m^2≤ e^2 := pow_le_pow_left₀ nonnegM mE 2
  have sNonneg : 0≤ x^2+y^2 := by positivity
  have sBound : x^2+y^2≤ e^2 := shape.trans tSq
  have qBound : q₁^2+q₂^2≤ e^2 := gradient.trans mSq
  have q1Sq : q₁^2≤ e^2 := by linarith [qBound,sq_nonneg q₂]
  have q2Sq : q₂^2≤ e^2 := by linarith [qBound,sq_nonneg q₁]
  have xe : |x|≤ e := root x e eNonneg (by linarith [sBound,sq_nonneg y])
  have ye : |y|≤ e := root y e eNonneg (by linarith [sBound,sq_nonneg x])
  have q1e : |q₁|≤ e := root q₁ e eNonneg q1Sq
  have q2e : |q₂|≤ e := root q₂ e eNonneg q2Sq
  have e2 : e^2≤ e/100 := by
    calc e^2=e*e := sq e
      _≤ e*(1/100) := mul_le_mul_of_nonneg_left eSmall eNonneg
      _=e/100 := by ring
  have e3 : e*e^2≤ e^2/100 := by
    calc e*e^2=e^2*e := by ring
      _≤ e^2*(1/100) := mul_le_mul_of_nonneg_left eSmall (sq_nonneg e)
      _=e^2/100 := by ring
  have eTiny : e^2≤1/10000 := by
    calc e^2≤(1/100)^2 := pow_le_pow_left₀ eNonneg eSmall 2
      _=1/10000 := by norm_num
  have sOne : x^2+y^2≤1 := by linarith
  have term1 : |-2*(x^2+y^2)+(x^2+y^2)^2|≤2*e^2 := by
    have square : (x^2+y^2)^2≤ x^2+y^2 := by
      calc (x^2+y^2)^2=(x^2+y^2)*(x^2+y^2) := sq _
        _≤(x^2+y^2)*1 := mul_le_mul_of_nonneg_left sOne sNonneg
        _=x^2+y^2 := mul_one _
    rw [abs_le]
    constructor
    · linarith [sBound,sq_nonneg (x^2+y^2)]
    · linarith [square,sNonneg,sq_nonneg e]
  have twoX : |2*x|≤2*e := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have factorMinus : |1-2*x+(x^2+y^2)|≤2 := by
    obtain ⟨l,r⟩ := abs_le.mp twoX
    rw [abs_le]
    constructor <;> linarith [sBound,eTiny,sNonneg]
  have factorPlus : |1+2*x+(x^2+y^2)|≤2 := by
    obtain ⟨l,r⟩ := abs_le.mp twoX
    rw [abs_le]
    constructor <;> linarith [sBound,eTiny,sNonneg]
  have term2 : |q₂^2*(1-2*x+(x^2+y^2))|≤2*q₂^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg q₂)]
    exact (mul_le_mul_of_nonneg_left factorMinus (sq_nonneg q₂)).trans_eq (by ring)
  have term3 : |q₁^2*(1+2*x+(x^2+y^2))|≤2*q₁^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg q₁)]
    exact (mul_le_mul_of_nonneg_left factorPlus (sq_nonneg q₁)).trans_eq (by ring)
  have qq : |q₁| * |q₂|≤ e*e := mul_le_mul q1e q2e (abs_nonneg _) eNonneg
  have term4 : |4*y*(q₁*q₂)|≤4*(e*e^2) := by
    have hyq : |y| * (|q₁| * |q₂|)≤ e*(e*e) := mul_le_mul ye qq (by positivity) eNonneg
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have : e*(e*e)=e*e^2 := by ring
    linarith
  have gramClose : |E*G-F^2-1|≤5*e^2 := by
    rw [identity]
    have a1 := abs_add_le (-2*(x^2+y^2)+(x^2+y^2)^2+q₂^2*(1-2*x+(x^2+y^2))+
      q₁^2*(1+2*x+(x^2+y^2))) (4*y*(q₁*q₂))
    have a2 := abs_add_le (-2*(x^2+y^2)+(x^2+y^2)^2+q₂^2*(1-2*x+(x^2+y^2)))
      (q₁^2*(1+2*x+(x^2+y^2)))
    have a3 := abs_add_le (-2*(x^2+y^2)+(x^2+y^2)^2) (q₂^2*(1-2*x+(x^2+y^2)))
    linarith only [a1,a2,a3,term1,term2,term3,term4,qBound,e3,sq_nonneg e]
  have gramLower : 81/100≤ E*G-F^2 := by
    have := (abs_le.mp gramClose).1
    linarith
  have Dlower : 9/10≤ D := by
    rw [dDef,show (9:ℝ)/10=Real.sqrt ((9/10)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have Dpos : 0< D := lt_of_lt_of_le (by norm_num) Dlower
  have Dsq : D^2=E*G-F^2 := by rw [dDef]; exact Real.sq_sqrt (by linarith)
  have Dclose : |D-1|≤5*e^2 := by
    have prod : |D-1| * (D+1)=|E*G-F^2-1| := by
      rw [←Dsq,show D^2-1=(D-1)*(D+1) by ring,abs_mul,abs_of_pos (by linarith : 0< D+1)]
    have : |D-1|≤|D-1| * (D+1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith
  have Dsmall : |D-1|≤ e/20 := by linarith
  have eD : e*(9/10)≤ e*D := mul_le_mul_of_nonneg_left Dlower eNonneg
  refine ⟨Dlower,?_,?_,?_,?_⟩
  · have g1 : |G-1|≤2*e+2*e^2 := by
      rw [gDef]
      have b1 := abs_add_le (2*x+(x^2+y^2)) (q₂^2)
      have b2 := abs_add_le (2*x) (x^2+y^2)
      rw [abs_of_nonneg sNonneg] at b2
      rw [abs_of_nonneg (sq_nonneg q₂)] at b1
      linarith
    have numerator : |G-D|≤|G-1|+|D-1| := by
      have := abs_sub_le G 1 D
      rw [abs_sub_comm 1 D] at this
      exact this
    rw [show G/D-1=(G-D)/D by field_simp,abs_div,abs_of_pos Dpos,div_le_iff₀ Dpos]
    linarith
  · have numerator : |F|≤2*e+e*e := by
      have b1 := abs_add_le (-2*y) (q₁*q₂)
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at b1
      rw [fDef]
      linarith
    rw [abs_div,abs_of_pos Dpos,div_le_iff₀ Dpos]
    linarith [numerator,eD,e2,sq e]
  · have g1 : |E-1|≤2*e+2*e^2 := by
      rw [eDef]
      have b1 := abs_add_le (-(2*x)+(x^2+y^2)) (q₁^2)
      have b2 := abs_add_le (-(2*x)) (x^2+y^2)
      rw [abs_neg] at b2
      rw [abs_of_nonneg sNonneg] at b2
      rw [abs_of_nonneg (sq_nonneg q₁)] at b1
      linarith
    have numerator : |E-D|≤|E-1|+|D-1| := by
      have := abs_sub_le E 1 D
      rw [abs_sub_comm 1 D] at this
      exact this
    rw [show E/D-1=(E-D)/D by field_simp,abs_div,abs_of_pos Dpos,div_le_iff₀ Dpos]
    linarith
  · have rewrite : 1-(1-(x^2+y^2))/D+(q₁^2+q₂^2)/(2*D)=
        ((D-1)+(x^2+y^2)+(q₁^2+q₂^2)/2)/D := by
      field_simp
      ring
    rw [rewrite,abs_div,abs_of_pos Dpos,div_le_iff₀ Dpos]
    have b1 := abs_add_le ((D-1)+(x^2+y^2)) ((q₁^2+q₂^2)/2)
    have b2 := abs_add_le (D-1) (x^2+y^2)
    rw [abs_of_nonneg sNonneg] at b2
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤(q₁^2+q₂^2)/2)] at b1
    linarith

/-- The diffusion perturbation `a₁₁ = G/D - 1`. -/
noncomputable def normalGraphCoeffXX (g b c u ux uy : ℝ) : ℝ :=
  normalGraphG g b c u ux uy/normalGraphArea g b c u ux uy-1

/-- The diffusion perturbation `a₁₂ = -F/D`. -/
noncomputable def normalGraphCoeffXY (g b c u ux uy : ℝ) : ℝ :=
  -(normalGraphF g b c u ux uy/normalGraphArea g b c u ux uy)

/-- The diffusion perturbation `a₂₂ = E/D - 1`. -/
noncomputable def normalGraphCoeffYY (g b c u ux uy : ℝ) : ℝ :=
  normalGraphE g b c u ux uy/normalGraphArea g b c u ux uy-1

/-- The first drift coefficient. -/
noncomputable def normalGraphDriftX (g b c u ux uy : ℝ) : ℝ :=
  (b*ux+c*uy)/normalGraphArea g b c u ux uy

/-- The second drift coefficient. -/
noncomputable def normalGraphDriftY (g b c u ux uy : ℝ) : ℝ :=
  (c*ux-b*uy)/normalGraphArea g b c u ux uy

/-- The relative error `κ` of the Jacobi potential. -/
noncomputable def normalGraphPotentialError (g b c u ux uy : ℝ) : ℝ :=
  1-(g-u^2*((b^2+c^2)/g))/normalGraphArea g b c u ux uy+
    (ux^2+uy^2)/(2*normalGraphArea g b c u ux uy)

/-- The exact divergence-form decomposition of the coefficients of the weak
minimal-graph equation. -/
theorem normal_graph_coefficient_identities {g b c u ux uy : ℝ} (positiveG : 0< g)
    (positiveD : 0< normalGraphArea g b c u ux uy) :
    normalGraphFluxX g b c u ux uy=(1+normalGraphCoeffXX g b c u ux uy)*ux+
        normalGraphCoeffXY g b c u ux uy*uy ∧
      normalGraphFluxY g b c u ux uy=normalGraphCoeffXY g b c u ux uy*ux+
        (1+normalGraphCoeffYY g b c u ux uy)*uy ∧
      normalGraphSource g b c u ux uy=-(2*(b^2+c^2)/g)*u+
        (normalGraphDriftX g b c u ux uy*ux+normalGraphDriftY g b c u ux uy*uy)+
        normalGraphPotentialError g b c u ux uy*(2*(b^2+c^2)/g)*u := by
  have gne : g≠0 := positiveG.ne'
  have dne : normalGraphArea g b c u ux uy≠0 := positiveD.ne'
  refine ⟨?_,?_,?_⟩
  · unfold normalGraphFluxX normalGraphCoeffXX normalGraphCoeffXY
    field_simp
    ring
  · unfold normalGraphFluxY normalGraphCoeffXY normalGraphCoeffYY
    field_simp
    ring
  · unfold normalGraphSource normalGraphDriftX normalGraphDriftY normalGraphPotentialError
      normalGraphE normalGraphF normalGraphG
    field_simp
    ring

/-- Pointwise coefficient bounds: if `|u||A|+|∇u| ≤ 1/100` in the conformal
normalization (`|A|² = 2(b²+c²)/g²`, `|∇u|² = (u_x²+u_y²)/g`), then the
normal graph is regular and the coefficients obey CM's quadratic bounds. -/
theorem normal_graph_coefficient_bounds {g b c u ux uy : ℝ} (positiveG : 0< g)
    (small : |u| * Real.sqrt (2*(b^2+c^2)/g/g)+Real.sqrt ((ux^2+uy^2)/g)≤1/100) :
    let ε := |u| * Real.sqrt (2*(b^2+c^2)/g/g)+Real.sqrt ((ux^2+uy^2)/g)
    0< normalGraphArea g b c u ux uy ∧
      |normalGraphCoeffXX g b c u ux uy|≤3*ε ∧ |normalGraphCoeffXY g b c u ux uy|≤3*ε ∧
      |normalGraphCoeffYY g b c u ux uy|≤3*ε ∧ |normalGraphPotentialError g b c u ux uy|≤ε ∧
      |normalGraphDriftX g b c u ux uy|≤ Real.sqrt (2*(b^2+c^2)/g/g)*Real.sqrt (ux^2+uy^2) ∧
      |normalGraphDriftY g b c u ux uy|≤ Real.sqrt (2*(b^2+c^2)/g/g)*Real.sqrt (ux^2+uy^2) := by
  intro ε
  have sgpos : 0< Real.sqrt g := Real.sqrt_pos.mpr positiveG
  have sgsq : Real.sqrt g^2=g := Real.sq_sqrt positiveG.le
  have rnn : 0≤ Real.sqrt (b^2+c^2) := Real.sqrt_nonneg _
  have wnn : 0≤ Real.sqrt (ux^2+uy^2) := Real.sqrt_nonneg _
  have rsq : Real.sqrt (b^2+c^2)^2=b^2+c^2 := Real.sq_sqrt (by positivity)
  have wsq : Real.sqrt (ux^2+uy^2)^2=ux^2+uy^2 := Real.sq_sqrt (by positivity)
  have curvature : Real.sqrt (2*(b^2+c^2)/g/g)=Real.sqrt 2*Real.sqrt (b^2+c^2)/g := by
    rw [show 2*(b^2+c^2)/g/g=2*(b^2+c^2)/g^2 by ring,Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq positiveG.le,Real.sqrt_mul (by norm_num)]
  have gradient : Real.sqrt ((ux^2+uy^2)/g)=Real.sqrt (ux^2+uy^2)/Real.sqrt g :=
    Real.sqrt_div' _ positiveG.le
  obtain ⟨x,hx⟩ : ∃ x : ℝ,x=u*b/g := ⟨_,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y : ℝ,y=u*c/g := ⟨_,rfl⟩
  obtain ⟨q₁,hq₁⟩ : ∃ q : ℝ,q=ux/Real.sqrt g := ⟨_,rfl⟩
  obtain ⟨q₂,hq₂⟩ : ∃ q : ℝ,q=uy/Real.sqrt g := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℝ,t=|u| * Real.sqrt (b^2+c^2)/g := ⟨_,rfl⟩
  obtain ⟨m,hm⟩ : ∃ m : ℝ,m=Real.sqrt (ux^2+uy^2)/Real.sqrt g := ⟨_,rfl⟩
  have tnn : 0≤ t := by rw [ht]; positivity
  have mnn : 0≤ m := by rw [hm]; positivity
  have q1sq : q₁^2=ux^2/g := by rw [hq₁,div_pow,sgsq]
  have q2sq : q₂^2=uy^2/g := by rw [hq₂,div_pow,sgsq]
  have q12 : q₁*q₂=ux*uy/g := by rw [hq₁,hq₂,div_mul_div_comm,←sq,sgsq]
  have shapeEq : x^2+y^2=u^2*((b^2+c^2)/g)/g := by
    rw [hx,hy]
    field_simp
  have tsq : t^2=u^2*((b^2+c^2)/g)/g := by
    rw [ht,div_pow,mul_pow,sq_abs,rsq]
    field_simp
  have shape : x^2+y^2≤ t^2 := by rw [shapeEq,tsq]
  have msq : m^2=(ux^2+uy^2)/g := by rw [hm,div_pow,wsq,sgsq]
  have grad : q₁^2+q₂^2≤ m^2 := le_of_eq (by rw [q1sq,q2sq,msq]; ring)
  have sqrt2 : 10/9≤ Real.sqrt 2 := by
    rw [show (10:ℝ)/9=Real.sqrt ((10/9)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have tle : t≤|u| * Real.sqrt (2*(b^2+c^2)/g/g) := by
    rw [curvature,ht,mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (by linarith)) (abs_nonneg u)
  have mle : m=Real.sqrt ((ux^2+uy^2)/g) := by rw [hm,gradient]
  have tmSmall : t+m≤1/100 := by linarith
  have tmle : t+m≤ε := by
    show t+m≤|u| * Real.sqrt (2*(b^2+c^2)/g/g)+Real.sqrt ((ux^2+uy^2)/g)
    linarith
  obtain ⟨D',hD'⟩ : ∃ D' : ℝ,D'=Real.sqrt ((1-2*x+(x^2+y^2)+q₁^2)*(1+2*x+(x^2+y^2)+q₂^2)-
      (-2*y+q₁*q₂)^2) := ⟨_,rfl⟩
  have bounds := normal_graph_normalized_bounds tnn mnn shape grad tmSmall
  simp only [←hD'] at bounds
  obtain ⟨Dlower,bXX,bXY,bYY,bK⟩ := bounds
  have scaleE : normalGraphE g b c u ux uy=g*(1-2*x+(x^2+y^2)+q₁^2) := by
    unfold normalGraphE
    rw [q1sq,shapeEq,hx]
    field_simp
  have scaleF : normalGraphF g b c u ux uy=g*(-2*y+q₁*q₂) := by
    unfold normalGraphF
    rw [q12,hy]
    field_simp
  have scaleG : normalGraphG g b c u ux uy=g*(1+2*x+(x^2+y^2)+q₂^2) := by
    unfold normalGraphG
    rw [q2sq,shapeEq,hx]
    field_simp
  have scaleD : normalGraphArea g b c u ux uy=g*D' := by
    unfold normalGraphArea
    rw [scaleE,scaleF,scaleG,hD',show g*(1-2*x+(x^2+y^2)+q₁^2)*(g*(1+2*x+(x^2+y^2)+q₂^2))-
      (g*(-2*y+q₁*q₂))^2=g^2*((1-2*x+(x^2+y^2)+q₁^2)*(1+2*x+(x^2+y^2)+q₂^2)-(-2*y+q₁*q₂)^2)
      by ring,Real.sqrt_mul (sq_nonneg g),Real.sqrt_sq positiveG.le]
  have Dpos : 0< D' := lt_of_lt_of_le (by norm_num) Dlower
  have areaPos : 0< normalGraphArea g b c u ux uy := by rw [scaleD]; positivity
  have one : 1≤ Real.sqrt 2*D' := by
    have := mul_le_mul sqrt2 Dlower (by norm_num) (by positivity)
    linarith
  refine ⟨areaPos,?_,?_,?_,?_,?_,?_⟩
  · have : normalGraphCoeffXX g b c u ux uy=(1+2*x+(x^2+y^2)+q₂^2)/D'-1 := by
      unfold normalGraphCoeffXX
      rw [scaleG,scaleD,mul_div_mul_left _ _ positiveG.ne']
    rw [this]
    linarith
  · have : normalGraphCoeffXY g b c u ux uy=-((-2*y+q₁*q₂)/D') := by
      unfold normalGraphCoeffXY
      rw [scaleF,scaleD,mul_div_mul_left _ _ positiveG.ne']
    rw [this,abs_neg]
    linarith
  · have : normalGraphCoeffYY g b c u ux uy=(1-2*x+(x^2+y^2)+q₁^2)/D'-1 := by
      unfold normalGraphCoeffYY
      rw [scaleE,scaleD,mul_div_mul_left _ _ positiveG.ne']
    rw [this]
    linarith
  · have : normalGraphPotentialError g b c u ux uy=
        1-(1-(x^2+y^2))/D'+(q₁^2+q₂^2)/(2*D') := by
      unfold normalGraphPotentialError
      rw [scaleD,shapeEq,q1sq,q2sq]
      field_simp
    rw [this]
    linarith
  · have cs : |b*ux+c*uy|≤ Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2) := by
      rw [←Real.sqrt_mul (by positivity : (0:ℝ)≤ b^2+c^2) (ux^2+uy^2),←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (b*uy-c*ux)])
    unfold normalGraphDriftX
    rw [abs_div,abs_of_pos areaPos,div_le_iff₀ areaPos,curvature,scaleD]
    have key : Real.sqrt 2*Real.sqrt (b^2+c^2)/g*Real.sqrt (ux^2+uy^2)*(g*D')=
        Real.sqrt 2*D'*(Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2)) := by
      field_simp
    rw [key]
    calc |b*ux+c*uy|≤ Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2) := cs
      _=1*(Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2)) := (one_mul _).symm
      _≤ Real.sqrt 2*D'*(Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2)) :=
        mul_le_mul_of_nonneg_right one (mul_nonneg rnn wnn)
  · have cs : |c*ux-b*uy|≤ Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2) := by
      rw [←Real.sqrt_mul (by positivity : (0:ℝ)≤ b^2+c^2) (ux^2+uy^2),←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (c*uy+b*ux)])
    unfold normalGraphDriftY
    rw [abs_div,abs_of_pos areaPos,div_le_iff₀ areaPos,curvature,scaleD]
    have key : Real.sqrt 2*Real.sqrt (b^2+c^2)/g*Real.sqrt (ux^2+uy^2)*(g*D')=
        Real.sqrt 2*D'*(Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2)) := by
      field_simp
    rw [key]
    calc |c*ux-b*uy|≤ Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2) := cs
      _=1*(Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2)) := (one_mul _).symm
      _≤ Real.sqrt 2*D'*(Real.sqrt (b^2+c^2)*Real.sqrt (ux^2+uy^2)) :=
        mul_le_mul_of_nonneg_right one (mul_nonneg rnn wnn)

/-- The Jacobi potential density of a regular harmonic conformal chart in the
Weingarten coefficients: `P = 2(b²+c²)/g`. -/
theorem jacobiPotentialDensity_weingarten {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hreg : ∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p => X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Function.Injective (fderiv ℝ X w)) :
    jacobiPotentialDensity X z=2*(normalGraphChartShapeB X z^2+normalGraphChartShapeC X z^2)/
      normalGraphChartMetric X z := by
  have frame := harmonic_chart_weingarten_frame hreg
  have h1 := frame.nxnx
  have h2 := frame.nyny
  show planePartial 1 (harmonicChartNormal X) z ⬝ᵥ planePartial 1 (harmonicChartNormal X) z+
    planePartial I (harmonicChartNormal X) z ⬝ᵥ planePartial I (harmonicChartNormal X) z=_
  rw [h1,h2]
  unfold normalGraphChartShapeB normalGraphChartShapeC normalGraphChartMetric
  ring

/-- The Gram determinant of a normal graph in the chart scalars. -/
theorem normal_graph_coordinateGram {X : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hreg : ∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p => X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Function.Injective (fderiv ℝ X w))
    (du : DifferentiableAt ℝ u z) :
    coordinateGram (fun w => X w+u w • harmonicChartNormal X w) z=
      normalGraphE (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
          (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)*
        normalGraphG (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
          (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)-
      normalGraphF (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
          (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)^2 := by
  have frame := harmonic_chart_weingarten_frame hreg
  have analytic : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hreg.self_of_nhds.1 j)
  have normalData := harmonicChartNormal_data analytic hreg.self_of_nhds.2.1 hreg.self_of_nhds.2.2
  have dX : DifferentiableAt ℝ X z := analytic.differentiableAt
  have dN : DifferentiableAt ℝ (harmonicChartNormal X) z := normalData.1.differentiableAt
  have derivY (v : ℂ) : fderiv ℝ (fun w => X w+u w • harmonicChartNormal X w) z v=
      planePartial v X z+(u z • planePartial v (harmonicChartNormal X) z+
        fderiv ℝ u z v • harmonicChartNormal X z) := by
    have has : HasFDerivAt (fun w => X w+u w • harmonicChartNormal X w) _ z :=
      dX.hasFDerivAt.add (du.hasFDerivAt.smul dN.hasFDerivAt)
    rw [has.fderiv]
    rfl
  obtain ⟨EE,EF,GG,-,-,-,-,-,-⟩ := normal_graph_frame_products frame (derivY 1) (derivY I)
  unfold coordinateGram
  rw [EE,EF,GG]
  rfl

/-- **The minimal-graph equation in divergence form** (CM I Lemma II.2.10,
CM II Lemma 2.4, chart form). Let `X` be a regular harmonic conformal chart
on an open set `Ω`, `u` smooth on `Ω` with `|u||A|+|∇u| ≤ 1/100` there (in
the chart's conformal normalization), and assume the normal graph
`X+uN` is minimal on `Ω`. Then for every test function supported in `Ω`,
`∫ ⟨(I+a)∇u,∇φ⟩ + (-P u + ⟨β,∇u⟩ + κ P u) φ = 0`, i.e. weakly
`Δu + P u = div(a∇u) + ⟨β,∇u⟩ + κ P u`, with the coefficients of
`normal_graph_chart_coefficient_bounds`. -/
theorem normal_graph_minimal_divergence_form {X : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {Ω : Set ℂ}
    (openΩ : IsOpen Ω) (harmonic : ∀ z∈Ω,∀ j,HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈Ω,ConformalCoordinateDerivatives X z)
    (regularX : ∀ z∈Ω,Function.Injective (fderiv ℝ X z))
    (smoothU : ContDiffOn ℝ ∞ u Ω)
    (small : ∀ z∈Ω,|u z| * Real.sqrt (jacobiPotentialDensity X z/normalGraphChartMetric X z)+
      Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/normalGraphChartMetric X z)≤1/100)
    (minimal : ∀ z∈Ω,
      coordinateMeanCurvature (fun w => X w+u w • harmonicChartNormal X w) z=0)
    {φ : ℂ → ℝ} (smoothφ : ContDiff ℝ ∞ φ) (compactφ : HasCompactSupport φ)
    (supportφ : tsupport φ ⊆ Ω) :
    (∫ z,fderiv ℝ φ z 1*((1+normalGraphCoeffXX (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I))*fderiv ℝ u z 1+normalGraphCoeffXY (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I)*fderiv ℝ u z I)+
      fderiv ℝ φ z I*(normalGraphCoeffXY (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I)*fderiv ℝ u z 1+(1+normalGraphCoeffYY (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I))*fderiv ℝ u z I)+
      φ z*(-jacobiPotentialDensity X z*u z+
        (normalGraphDriftX (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
            (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)*fderiv ℝ u z 1+
          normalGraphDriftY (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
            (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)*fderiv ℝ u z I)+
        normalGraphPotentialError (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
            (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)*
          jacobiPotentialDensity X z*u z))=0 := by
  have hreg (z : ℂ) (hz : z∈Ω) : ∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p => X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Function.Injective (fderiv ℝ X w) := by
    filter_upwards [openΩ.mem_nhds hz] with w hw
    exact ⟨harmonic w hw,conformal w hw,regularX w hw⟩
  have potential (z : ℂ) (hz : z∈Ω) := jacobiPotentialDensity_weingarten (hreg z hz)
  have gpos (z : ℂ) (hz : z∈Ω) : 0< normalGraphChartMetric X z :=
    (harmonic_chart_weingarten_frame (hreg z hz)).metric_pos
  have bounds (z : ℂ) (hz : z∈Ω) := by
    have hsmall := small z hz
    rw [potential z hz] at hsmall
    exact normal_graph_coefficient_bounds (gpos z hz) hsmall
  have regularY (z : ℂ) (hz : z∈Ω) :
      0< coordinateGram (fun w => X w+u w • harmonicChartNormal X w) z := by
    have du : DifferentiableAt ℝ u z :=
      (smoothU.contDiffAt (openΩ.mem_nhds hz)).differentiableAt (by simp)
    rw [normal_graph_coordinateGram (hreg z hz) du]
    exact Real.sqrt_pos.mp (bounds z hz).1
  have weak := normal_graph_minimal_weak_equation openΩ harmonic conformal regularX smoothU
    regularY minimal smoothφ compactφ supportφ
  refine (integral_congr_ae ?_).trans weak
  filter_upwards with z
  by_cases hz : z∈Ω
  · obtain ⟨i1,i2,i3⟩ := normal_graph_coefficient_identities (gpos z hz) (bounds z hz).1
    rw [i1,i2,i3,potential z hz]
  · have outside : z∉tsupport φ := fun h => hz (supportφ h)
    have zeroDφ : fderiv ℝ φ z=0 := by
      simpa using (notMem_tsupport_iff_eventuallyEq.mp outside).fderiv_eq
    rw [zeroDφ,image_eq_zero_of_notMem_tsupport outside]
    simp

/-- The coefficient bounds of `normal_graph_minimal_divergence_form` at each
point of the chart, with `ε = |u||A| + |∇u|` in the conformal normalization. -/
theorem normal_graph_chart_coefficient_bounds {X : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hreg : ∀ᶠ w in 𝓝 z,(∀ j,HarmonicAt (fun p => X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Function.Injective (fderiv ℝ X w))
    (small : |u z| * Real.sqrt (jacobiPotentialDensity X z/normalGraphChartMetric X z)+
      Real.sqrt (((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/normalGraphChartMetric X z)≤1/100) :
    let g := normalGraphChartMetric X z
    let b := normalGraphChartShapeB X z
    let c := normalGraphChartShapeC X z
    let ux := fderiv ℝ u z 1
    let uy := fderiv ℝ u z I
    let ε := |u z| * Real.sqrt (jacobiPotentialDensity X z/g)+Real.sqrt ((ux^2+uy^2)/g)
    0< normalGraphArea g b c (u z) ux uy ∧
      |normalGraphCoeffXX g b c (u z) ux uy|≤3*ε ∧ |normalGraphCoeffXY g b c (u z) ux uy|≤3*ε ∧
      |normalGraphCoeffYY g b c (u z) ux uy|≤3*ε ∧
      |normalGraphPotentialError g b c (u z) ux uy|≤ε ∧
      |normalGraphDriftX g b c (u z) ux uy|≤
        Real.sqrt (jacobiPotentialDensity X z/g)*Real.sqrt (ux^2+uy^2) ∧
      |normalGraphDriftY g b c (u z) ux uy|≤
        Real.sqrt (jacobiPotentialDensity X z/g)*Real.sqrt (ux^2+uy^2) := by
  intro g b c ux uy ε
  have potential := jacobiPotentialDensity_weingarten hreg
  have gpos : 0< g := (harmonic_chart_weingarten_frame hreg).metric_pos
  have hsmall := small
  rw [potential] at hsmall
  have result := normal_graph_coefficient_bounds gpos hsmall
  simp only [ε,potential]
  exact result

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_graph_normalized_bounds
#print axioms TwoAxisHelicoid.normal_graph_coefficient_identities
#print axioms TwoAxisHelicoid.normal_graph_coefficient_bounds
#print axioms TwoAxisHelicoid.jacobiPotentialDensity_weingarten
#print axioms TwoAxisHelicoid.normal_graph_coordinateGram
#print axioms TwoAxisHelicoid.normal_graph_minimal_divergence_form
#print axioms TwoAxisHelicoid.normal_graph_chart_coefficient_bounds
