import TwoAxisHelicoid.PaperMultiplierPositiveLift
import TwoAxisHelicoid.TangentPhaseMonodromy
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Complex.CoveringMap

/-! Actual positivity lifts along rotating tangent vectors. The tangent
vector is a unit complex number in the genuine tangent fiber of the flat torus.
All lift spaces below use the constructed analytic line bundle and actual μ.
No intrinsic H₁ quadratic form is postulated by these definitions. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def HasClosedPositiveDirectionLift (γ : unitInterval → PeriodTorus L)
    (w : unitInterval → Circle) : Prop :=
  ∃ g : C(unitInterval,(analyticMultiplierBundleCore L χ).TotalSpace),
    (fun s => (g s).1)=γ ∧ g 1=g 0 ∧
    ∀ s, ∃ r : ℝ, 0<r ∧ (multiplierSpinCotangentMap L χ (g s)).2
      (show TangentSpace 𝓘(ℂ) (g s).1 from (w s : ℂ))=(r : ℂ)

def HasClosedNormalizedDirectionLift (γ : unitInterval → PeriodTorus L)
    (w : unitInterval → Circle) : Prop :=
  ∃ g : C(unitInterval,(analyticMultiplierBundleCore L χ).TotalSpace),
    (fun s => (g s).1)=γ ∧ g 1=g 0 ∧
    ∀ s, (show ℂ from (g s).2)^2*(w s : ℂ)=1

/-- The radius is a genuine globally continuous function on the line
bundle, even though the raw choice of a fiber coefficient need not be. -/
def multiplierBundleRadius (v : (analyticMultiplierBundleCore L χ).TotalSpace) : ℝ :=
  Real.sqrt ‖(show ℂ from v.2)^2‖

theorem multiplierBundleRadius_continuous : Continuous (multiplierBundleRadius L χ) :=
  Real.continuous_sqrt.comp (multiplier_bundle_square_analytic L χ).continuous.norm

def multiplierBundleUnitNormalize (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (analyticMultiplierBundleCore L χ).TotalSpace :=
  multiplierFiberScale L χ (((multiplierBundleRadius L χ v : ℝ) : ℂ)⁻¹,v)

theorem multiplier_positive_radius {v : (analyticMultiplierBundleCore L χ).TotalSpace}
    {w : Circle} {r : ℝ} (hr : 0<r) (he : (show ℂ from v.2)^2*(w : ℂ)=(r : ℂ)) :
    0<multiplierBundleRadius L χ v ∧
      ((multiplierBundleRadius L χ v : ℝ) : ℂ)^2=(r : ℂ) := by
  have hn : ‖(show ℂ from v.2)^2‖=r := by
    calc
      ‖(show ℂ from v.2)^2‖=‖(show ℂ from v.2)^2*(w : ℂ)‖ := by
        rw [norm_mul,Circle.norm_coe,mul_one]
      _=r := by rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  constructor
  · change 0<Real.sqrt ‖(show ℂ from v.2)^2‖
    rw [hn]
    exact Real.sqrt_pos.mpr hr
  · change ((Real.sqrt ‖(show ℂ from v.2)^2‖ : ℝ) : ℂ)^2=(r : ℂ)
    rw [hn,← Complex.ofReal_pow,Real.sq_sqrt hr.le]

/-- Strict positive-real lifts are equivalent to lifts normalized to
μ(σ)(w)=1, without imposing any extra regularity hypothesis. -/
theorem closedPositiveDirectionLift_iff_normalized
    (γ : unitInterval → PeriodTorus L) (w : unitInterval → Circle) :
    HasClosedPositiveDirectionLift L χ γ w ↔ HasClosedNormalizedDirectionLift L χ γ w := by
  constructor
  · rintro ⟨g,hg,hclosed,hpositive⟩
    have hp (s : unitInterval) : 0<multiplierBundleRadius L χ (g s) := by
      obtain ⟨r,hr,he⟩ := hpositive s
      exact (multiplier_positive_radius L χ hr he).1
    have hc : Continuous (fun s => (((multiplierBundleRadius L χ (g s) : ℝ) : ℂ)⁻¹)) :=
      (Complex.continuous_ofReal.comp ((multiplierBundleRadius_continuous L χ).comp g.continuous)).inv₀
        (fun s => Complex.ofReal_ne_zero.mpr (ne_of_gt (hp s)))
    let h : C(unitInterval,(analyticMultiplierBundleCore L χ).TotalSpace) :=
      ⟨multiplierBundleUnitNormalize L χ ∘ g,
        (multiplierFiberScale_continuous L χ).comp (hc.prodMk g.continuous)⟩
    refine ⟨h,hg,congrArg (multiplierBundleUnitNormalize L χ) hclosed,?_⟩
    intro s
    obtain ⟨r,hr,he⟩ := hpositive s
    have hs := (multiplier_positive_radius L χ hr he).2
    change (show ℂ from (g s).2)^2*(w s : ℂ)=(r : ℂ) at he
    change ((((multiplierBundleRadius L χ (g s) : ℝ) : ℂ)⁻¹*(show ℂ from (g s).2))^2)*(w s : ℂ)=1
    rw [mul_pow,inv_pow,mul_assoc,he,← hs]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (hp s))))
  · rintro ⟨g,hg,hclosed,hnormal⟩
    exact ⟨g,hg,hclosed,fun s => ⟨1,by norm_num,hnormal s⟩⟩

def multiplierSquareRootCircle (v : MultiplierSquareRootCover L χ) : Circle :=
  ⟨(show ℂ from v.1.2),mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_pow_eq_one v.2 (by decide : 2≠0))⟩

theorem multiplierSquareRootCircle_square (v : MultiplierSquareRootCover L χ) :
    multiplierSquareRootCircle L χ v ^ 2=1 :=
  Circle.ext v.2

theorem circle_products_closed_iff (u v a b : Circle) (hu : u^2=v^2) (ha : a^2=b^2) :
    u*a=v*b ↔ (u=v ↔ a=b) := by
  rcases (circle_square_fibers u v).mp hu with rfl | rfl <;>
    rcases (circle_square_fibers a b).mp ha with rfl | rfl <;>
      simp [Circle.neg_ne_self]


theorem multiplierSquareRootCircle_eq_iff {v r : MultiplierSquareRootCover L χ}
    (hb : v.1.1=r.1.1) : multiplierSquareRootCircle L χ v=multiplierSquareRootCircle L χ r ↔ v=r := by
  constructor
  · intro h
    apply Subtype.ext
    apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
    exact Prod.ext hb (congrArg (fun a : Circle => (a : ℂ)) h)
  · rintro rfl
    rfl

theorem multiplierSquareRoot_lift_closes_iff
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1)
    (g : C(unitInterval,MultiplierSquareRootCover L χ))
    (hg : multiplierSquareRootProjection L χ ∘ g=γ) :
    g 1=g 0 ↔ χ ν=0 := by
  have hb : multiplierSquareRootProjection L χ (g 0)=periodTorusProjection L z :=
    (congrFun hg 0).trans γ.source
  obtain ⟨a,ha⟩ := multiplierSquareRoot_fiber_rep L χ z (g 0) hb
  have hm := multiplierSquareRoot_monodromy_of_lift L χ z γ f hf h0 ν h1 a
  rw [(multiplierSquareRootProjection_isCoveringMap L χ).monodromy_eq_apply_one hg ha] at hm
  rw [hm,ha,(multiplierSquareRootPlane_fiber_injective L χ z).eq_iff]
  exact sub_eq_self

/-- The exact positivity-lift criterion for a rotating nonzero unit tangent
field: its half-angle lift must have the same endpoint sign as the lattice spin
character. Both sides are computed using actual continuous bundle maps. -/
theorem closedPositiveDirectionLift_iff_halfAngle
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1)
    (w u : C(unitInterval,Circle)) (hw : w 1=w 0) (hu : ∀ s, u s^2=w s) :
    HasClosedPositiveDirectionLift L χ γ w ↔ (u 1=u 0 ↔ χ ν=0) := by
  rw [closedPositiveDirectionLift_iff_normalized]
  constructor
  · rintro ⟨σ,hσ,hclosed,hunit⟩
    have hroot (s : unitInterval) :
        (show ℂ from (multiplierFiberScale L χ ((u s : ℂ),σ s)).2)^2=1 := by
      change ((u s : ℂ)*(show ℂ from (σ s).2))^2=1
      rw [mul_pow,mul_comm,← Circle.coe_pow,hu s]
      exact hunit s
    let g : C(unitInterval,MultiplierSquareRootCover L χ) :=
      ⟨fun s => ⟨multiplierFiberScale L χ ((u s : ℂ),σ s),hroot s⟩,
        ((multiplierFiberScale_continuous L χ).comp
          ((continuous_subtype_val.comp u.continuous).prodMk σ.continuous)).subtype_mk hroot⟩
    have hg : multiplierSquareRootProjection L χ ∘ g=γ := hσ
    have hgc := multiplierSquareRoot_lift_closes_iff L χ z γ f hf h0 ν h1 g hg
    have hc0 : (show ℂ from (σ 0).2)≠0 := by
      intro hzero
      have he := hunit 0
      rw [hzero,zero_pow (by decide : 2≠0),zero_mul] at he
      exact zero_ne_one he
    have heq : g 1=g 0 ↔ u 1=u 0 := by
      constructor
      · intro he
        have hval := congrArg (fun v : MultiplierSquareRootCover L χ => (show ℂ from v.1.2)) he
        change (u 1 : ℂ)*(show ℂ from (σ 1).2)=(u 0 : ℂ)*(show ℂ from (σ 0).2) at hval
        rw [hclosed] at hval
        exact Circle.ext (mul_right_cancel₀ hc0 hval)
      · intro he
        apply Subtype.ext
        change multiplierFiberScale L χ ((u 1 : ℂ),σ 1)=multiplierFiberScale L χ ((u 0 : ℂ),σ 0)
        rw [he,hclosed]
    exact heq.symm.trans hgc
  · intro hcriterion
    let g : C(unitInterval,MultiplierSquareRootCover L χ) :=
      ⟨fun s => latticeSignToSquareRoot L χ (latticeSignCoverMk L χ (f s,0)),
        (latticeSignToSquareRoot_continuous L χ).comp
          (QuotientAddGroup.continuous_mk.comp (f.continuous.prodMk continuous_const))⟩
    have hg : multiplierSquareRootProjection L χ ∘ g=γ := by
      funext s
      exact congrFun hf s
    have hgc := multiplierSquareRoot_lift_closes_iff L χ z γ f hf h0 ν h1 g hg
    have hb : (g 1).1.1=(g 0).1.1 :=
      ((congrFun hg 1).trans γ.target).trans ((congrFun hg 0).trans γ.source).symm
    let σ : C(unitInterval,(analyticMultiplierBundleCore L χ).TotalSpace) :=
      ⟨fun s => multiplierFiberScale L χ (((u s)⁻¹ : Circle),(g s).1),
        (multiplierFiberScale_continuous L χ).comp
          ((continuous_subtype_val.comp u.continuous.inv).prodMk
            (continuous_subtype_val.comp g.continuous))⟩
    refine ⟨σ,hg,?_,?_⟩
    · have hueq : ((u 1)⁻¹)^2=((u 0)⁻¹)^2 := by
        rw [inv_pow,inv_pow,hu 1,hu 0,hw]
      have hroot : multiplierSquareRootCircle L χ (g 1)^2=multiplierSquareRootCircle L χ (g 0)^2 := by
        rw [multiplierSquareRootCircle_square,multiplierSquareRootCircle_square]
      have he : (u 1)⁻¹*multiplierSquareRootCircle L χ (g 1)=
          (u 0)⁻¹*multiplierSquareRootCircle L χ (g 0) := by
        apply (circle_products_closed_iff _ _ _ _ hueq hroot).mpr
        rw [inv_inj,multiplierSquareRootCircle_eq_iff L χ hb,hgc]
        exact hcriterion
      apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
      exact Prod.ext hb (congrArg (fun a : Circle => (a : ℂ)) he)
    · intro s
      change (((u s : ℂ)⁻¹*(show ℂ from (g s).1.2))^2)*(w s : ℂ)=1
      rw [mul_pow,(g s).2,mul_one,inv_pow,← hu s,Circle.coe_pow]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero (u s)))


/-- In a real angle lift the criterion is equality of the actual angle
winding parity and the multiplier character, including nonzero winding. -/
theorem closedPositiveDirectionLift_iff_angle_turning
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1)
    (θ : C(unitInterval,ℝ)) (n : ℤ) (hθ : θ 1-θ 0=2*Real.pi*n) :
    HasClosedPositiveDirectionLift L χ γ (fun s => Circle.exp (θ s)) ↔ (n : ZMod 2)=χ ν := by
  let w : C(unitInterval,Circle) := ⟨fun s => Circle.exp (θ s),Circle.exp.continuous.comp θ.continuous⟩
  let u : C(unitInterval,Circle) := ⟨fun s => Circle.exp (θ s/2),
    Circle.exp.continuous.comp (θ.continuous.div_const 2)⟩
  have hw : w 1=w 0 := Circle.exp_eq_exp.mpr ⟨n,by linarith [hθ]⟩
  have hu (s : unitInterval) : u s^2=w s := by
    change Circle.exp (θ s/2)^2=Circle.exp (θ s)
    rw [← Circle.exp_natCast_mul]
    congr 1
    ring
  have h := closedPositiveDirectionLift_iff_halfAngle L χ z γ f hf h0 ν h1 w u hw hu
  change HasClosedPositiveDirectionLift L χ γ (fun s => Circle.exp (θ s)) ↔
    (Circle.exp (θ 1/2)=Circle.exp (θ 0/2) ↔ χ ν=0) at h
  rw [circle_half_angle_closes_iff_even θ n hθ,← ZMod.intCast_eq_zero_iff_even] at h
  rw [h]
  rcases zmod_two_cases (n : ZMod 2) with hn | hn <;>
    rcases zmod_two_cases (χ ν) with hc | hc <;> simp [hn,hc]

local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def circleLoopPath (w : C(unitInterval,Circle)) (hw : w 1=w 0) : Path (w 0) (w 0) :=
  ⟨w,rfl,hw⟩

/-- The standard topological winding number, defined by mathlib's actual
fundamental-group isomorphism with ℤ, after the standard circle homeomorphism. -/
def circleLoopWinding (w : C(unitInterval,Circle)) (hw : w 1=w 0) : ℤ :=
  AddCircle.windingNumber (.of (.mk ((circleLoopPath w hw).map
    AddCircle.homeomorphCircle'.symm.continuous)))

theorem circleLoopWinding_eq_lift (w : C(unitInterval,Circle)) (hw : w 1=w 0)
    (θ : C(unitInterval,ℝ)) (hθ : ∀ s, Circle.exp (θ s)=w s) :
    (circleLoopWinding w hw : ℝ)=(θ 1-θ 0)/(2*Real.pi) := by
  apply AddCircle.windingNumber_eq_div _ θ
  funext s
  apply AddCircle.homeomorphCircle'.injective
  change Circle.exp (θ s)=AddCircle.homeomorphCircle'
    (AddCircle.homeomorphCircle'.symm (w s))
  rw [Homeomorph.apply_symm_apply,hθ]

/-- Positivity is characterized by the standard fundamental-group winding
number, with no angle lift supplied as an additional input. -/
theorem closedPositiveDirectionLift_iff_winding
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1)
    (w : C(unitInterval,Circle)) (hw : w 1=w 0) :
    HasClosedPositiveDirectionLift L χ γ w ↔ (circleLoopWinding w hw : ZMod 2)=χ ν := by
  let θ : C(unitInterval,ℝ) := Circle.isCoveringMap_exp.liftPath
    (circleLoopPath w hw) (Complex.arg (w 0)) (Circle.exp_arg (w 0)).symm
  have hθ (s : unitInterval) : Circle.exp (θ s)=w s :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts
      (circleLoopPath w hw) (Complex.arg (w 0)) (Circle.exp_arg (w 0)).symm) s
  have ht : θ 1-θ 0=2*Real.pi*(circleLoopWinding w hw : ℝ) := by
    have hd := circleLoopWinding_eq_lift w hw θ hθ
    have hpi : 2*Real.pi≠0 := by positivity
    have hh := (eq_div_iff hpi).mp hd
    linarith
  have h := closedPositiveDirectionLift_iff_angle_turning L χ z γ f hf h0 ν h1
    θ (circleLoopWinding w hw) ht
  simpa only [hθ] using h


theorem circleLoop_exists_angle (w : C(unitInterval,Circle)) (hw : w 1=w 0) :
    ∃ θ : C(unitInterval,ℝ), ∀ s, Circle.exp (θ s)=w s := by
  exact ⟨Circle.isCoveringMap_exp.liftPath (circleLoopPath w hw)
    (Complex.arg (w 0)) (Circle.exp_arg (w 0)).symm,
    fun s => congrFun (Circle.isCoveringMap_exp.liftPath_lifts (circleLoopPath w hw)
      (Complex.arg (w 0)) (Circle.exp_arg (w 0)).symm) s⟩

def circleLoopQuotient (T w : C(unitInterval,Circle)) : C(unitInterval,Circle) :=
  ⟨fun s => T s/w s,T.continuous.mul w.continuous.inv⟩

theorem circleLoopQuotient_closed (T w : C(unitInterval,Circle))
    (hT : T 1=T 0) (hw : w 1=w 0) : circleLoopQuotient T w 1=circleLoopQuotient T w 0 := by
  change T 1/w 1=T 0/w 0
  rw [hT,hw]

/-- Relative turning is the actual winding of the quotient direction,
and equals the difference of the two fundamental-group winding numbers. -/
theorem circleLoopWinding_quotient (T w : C(unitInterval,Circle))
    (hT : T 1=T 0) (hw : w 1=w 0) :
    circleLoopWinding (circleLoopQuotient T w) (circleLoopQuotient_closed T w hT hw)=
      circleLoopWinding T hT-circleLoopWinding w hw := by
  obtain ⟨α,hα⟩ := circleLoop_exists_angle T hT
  obtain ⟨β,hβ⟩ := circleLoop_exists_angle w hw
  let δ : C(unitInterval,ℝ) := ⟨fun s => α s-β s,α.continuous.sub β.continuous⟩
  have hδ (s : unitInterval) : Circle.exp (δ s)=circleLoopQuotient T w s := by
    change Circle.exp (α s-β s)=T s/w s
    rw [Circle.exp_sub,hα,hβ]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,circleLoopWinding_eq_lift _ _ δ hδ,
    circleLoopWinding_eq_lift _ _ α hα,circleLoopWinding_eq_lift _ _ β hβ]
  dsimp [δ]
  ring

/-- The manuscript's wind(T,v)+1 expression, for a fixed tangent loop T,
is computed from the actual μ-positive lift condition. This proves independence
of the lifting vector field along that fixed loop; homology independence of
curve representatives is a separate assertion. -/
theorem positiveDirection_relativeWinding_add_one
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1)
    (T w : C(unitInterval,Circle)) (hT : T 1=T 0) (hw : w 1=w 0)
    (hpositive : HasClosedPositiveDirectionLift L χ γ w) :
    (circleLoopWinding (circleLoopQuotient T w) (circleLoopQuotient_closed T w hT hw) : ZMod 2)+1=
      (circleLoopWinding T hT : ZMod 2)+χ ν+1 := by
  have hχ := (closedPositiveDirectionLift_iff_winding L χ z γ f hf h0 ν h1 w hw).mp hpositive
  rw [circleLoopWinding_quotient T w hT hw,Int.cast_sub,hχ,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]

/-- The actual relative-winding expression is independent of which
positive lifting vector field is used, with all covering inputs explicit. -/
theorem positiveDirection_relativeWinding_independent
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1)
    (T v w : C(unitInterval,Circle)) (hT : T 1=T 0) (hv : v 1=v 0) (hw : w 1=w 0)
    (hpv : HasClosedPositiveDirectionLift L χ γ v) (hpw : HasClosedPositiveDirectionLift L χ γ w) :
    (circleLoopWinding (circleLoopQuotient T v) (circleLoopQuotient_closed T v hT hv) : ZMod 2)+1=
      (circleLoopWinding (circleLoopQuotient T w) (circleLoopQuotient_closed T w hT hw) : ZMod 2)+1 := by
  rw [positiveDirection_relativeWinding_add_one L χ z γ f hf h0 ν h1 T v hT hv hpv,
    positiveDirection_relativeWinding_add_one L χ z γ f hf h0 ν h1 T w hT hw hpw]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closedPositiveDirectionLift_iff_normalized

#print axioms TwoAxisHelicoid.Paper.closedPositiveDirectionLift_iff_halfAngle

#print axioms TwoAxisHelicoid.Paper.closedPositiveDirectionLift_iff_winding

#print axioms TwoAxisHelicoid.Paper.positiveDirection_relativeWinding_independent
