import TwoAxisHelicoid.PaperMultiplierSquareRootCover

/-! The positivity condition of Definition 8.1(4) for the actual multiplier
spin line and the global nonzero flat tangent vector. The normalization is
performed inside the genuine line bundle, and its continuity is proved from
its local trivializations. Continuous closed lifts give the necessary
condition for the paper's smooth lifts; no homology quadratic form is assumed. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def multiplierFiberScale (p : ℂ × (analyticMultiplierBundleCore L χ).TotalSpace) :
    (analyticMultiplierBundleCore L χ).TotalSpace := ⟨p.2.1,p.1 • p.2.2⟩

theorem multiplierFiberScale_continuous : Continuous (multiplierFiberScale L χ) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  have hp : ContinuousAt (fun q : ℂ × (analyticMultiplierBundleCore L χ).TotalSpace => q.2) p :=
    continuousAt_snd
  have h := (FiberBundle.continuousAt_totalSpace ℂ _).mp hp
  refine ⟨h.1,?_⟩
  have hc := continuousAt_fst.mul h.2
  convert hc using 1
  funext q
  change paritySign (χ (multiplierChartShift L q.2.1 p.2.1 q.2.1))*(q.1*(show ℂ from q.2.2))=
    q.1*(paritySign (χ (multiplierChartShift L q.2.1 p.2.1 q.2.1))*(show ℂ from q.2.2))
  ring

/-- Literal positivity of μ(v)(1), where 1 is the nonzero flat tangent
vector in the genuine quotient-torus tangent space. -/
def MultiplierPositiveAtUnit (v : (analyticMultiplierBundleCore L χ).TotalSpace) : Prop :=
  ∃ r : ℝ, 0<r ∧ (multiplierSpinCotangentMap L χ v).2
    (show TangentSpace 𝓘(ℂ) v.1 from (1 : ℂ))=(r : ℂ)

abbrev MultiplierPositiveUnit :=
  {v : (analyticMultiplierBundleCore L χ).TotalSpace // MultiplierPositiveAtUnit L χ v}

theorem multiplierPositiveAtUnit_iff (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    MultiplierPositiveAtUnit L χ v ↔ ∃ r : ℝ, 0<r ∧ (show ℂ from v.2)^2=(r : ℂ) := by
  change (∃ r : ℝ, 0<r ∧ (show ℂ from v.2)^2*1=(r : ℂ)) ↔ _
  simp only [mul_one]

def multiplierPositiveRadius (v : MultiplierPositiveUnit L χ) : ℝ :=
  Real.sqrt ((show ℂ from v.1.2)^2).re

theorem multiplierPositiveRadius_pos (v : MultiplierPositiveUnit L χ) :
    0<multiplierPositiveRadius L χ v := by
  obtain ⟨r,hr,he⟩ := (multiplierPositiveAtUnit_iff L χ v.1).mp v.2
  simp only [multiplierPositiveRadius,he,Complex.ofReal_re]
  exact Real.sqrt_pos.mpr hr

theorem multiplierPositiveRadius_square (v : MultiplierPositiveUnit L χ) :
    ((multiplierPositiveRadius L χ v : ℝ) : ℂ)^2=(show ℂ from v.1.2)^2 := by
  obtain ⟨r,hr,he⟩ := (multiplierPositiveAtUnit_iff L χ v.1).mp v.2
  simp only [multiplierPositiveRadius,he,Complex.ofReal_re]
  rw [← Complex.ofReal_pow,Real.sq_sqrt hr.le]

def multiplierPositiveNormalize (v : MultiplierPositiveUnit L χ) : MultiplierSquareRootCover L χ :=
  ⟨multiplierFiberScale L χ (((multiplierPositiveRadius L χ v : ℝ) : ℂ)⁻¹,v.1),by
    change (((multiplierPositiveRadius L χ v : ℝ) : ℂ)⁻¹*(show ℂ from v.1.2))^2=1
    rw [mul_pow,← multiplierPositiveRadius_square L χ v,inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (multiplierPositiveRadius_pos L χ v))))⟩

theorem multiplierPositiveRadius_continuous : Continuous (multiplierPositiveRadius L χ) :=
  Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((multiplier_bundle_square_analytic L χ).continuous.comp continuous_subtype_val))

theorem multiplierPositiveNormalize_continuous : Continuous (multiplierPositiveNormalize L χ) := by
  have hr : Continuous (fun v : MultiplierPositiveUnit L χ =>
      ((multiplierPositiveRadius L χ v : ℝ) : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp (multiplierPositiveRadius_continuous L χ)).inv₀
      (fun v => Complex.ofReal_ne_zero.mpr (ne_of_gt (multiplierPositiveRadius_pos L χ v)))
  exact ((multiplierFiberScale_continuous L χ).comp
    (hr.prodMk continuous_subtype_val)).subtype_mk _

@[simp] theorem multiplierPositiveNormalize_base (v : MultiplierPositiveUnit L χ) :
    multiplierSquareRootProjection L χ (multiplierPositiveNormalize L χ v)=v.1.1 := rfl

/-- Every genuine square root of dz already satisfies the paper's strict
positive-real condition, with value exactly 1. -/
def multiplierSquareRootPositive (v : MultiplierSquareRootCover L χ) : MultiplierPositiveUnit L χ :=
  ⟨v.1,1,by norm_num,multiplierSquareRoot_mu_unit L χ v⟩

theorem multiplierSquareRootPositive_continuous : Continuous (multiplierSquareRootPositive L χ) :=
  continuous_subtype_val.subtype_mk _

theorem multiplierPositiveNormalize_retract (v : MultiplierSquareRootCover L χ) :
    multiplierPositiveNormalize L χ (multiplierSquareRootPositive L χ v)=v := by
  apply Subtype.ext
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
  change (v.1.1,((Real.sqrt ((show ℂ from v.1.2)^2).re : ℝ) : ℂ)⁻¹*(show ℂ from v.1.2))=
    (v.1.1,(show ℂ from v.1.2))
  simp only [v.2,Complex.one_re,Real.sqrt_one,Complex.ofReal_one,inv_one]
  exact congrArg (fun z : ℂ => (v.1.1,z)) (one_mul (show ℂ from v.1.2))

/-- The fiber consists of the two actual roots obtained from any chosen
plane representative of its base point. -/
theorem multiplierSquareRoot_fiber_rep (z : ℂ) (v : MultiplierSquareRootCover L χ)
    (hv : multiplierSquareRootProjection L χ v=periodTorusProjection L z) :
    ∃ a : ZMod 2, v=multiplierSquareRootPlane L χ (z,a) := by
  obtain ⟨e,rfl⟩ := (multiplierSquareRootHomeomorph L χ).surjective v
  have he : latticeSignCoverProjection L χ e=latticeSignCoverProjection L χ (latticeSignCoverMk L χ (z,0)) :=
    (latticeSignToSquareRoot_projection L χ e).symm.trans hv
  rcases (latticeSignCoverProjection_fibers L χ e (latticeSignCoverMk L χ (z,0))).mp he with h | h
  · exact ⟨0,congrArg (latticeSignToSquareRoot L χ) h⟩
  · refine ⟨1,?_⟩
    rw [latticeSignCoverDeck_mk] at h
    change latticeSignToSquareRoot L χ e=multiplierSquareRootPlane L χ (z,1)
    rw [h,latticeSignToSquareRoot_mk,zero_add]


/-- A closed continuous lift satisfying exactly μ(σ)(1)>0. Smooth lifts
as in the manuscript are a special case, since smooth maps are continuous. -/
def HasClosedPositiveUnitLift (γ : unitInterval → PeriodTorus L) : Prop :=
  ∃ g : C(unitInterval,MultiplierPositiveUnit L χ),
    (fun s => (g s).1.1)=γ ∧ g 1=g 0

def HasClosedMultiplierSquareRootLift (γ : unitInterval → PeriodTorus L) : Prop :=
  ∃ g : C(unitInterval,MultiplierSquareRootCover L χ),
    multiplierSquareRootProjection L χ ∘ g=γ ∧ g 1=g 0

/-- Positivity does not add unproved analytic input: continuous positive
lifts and actual dz-square-root lifts are equivalent by the explicit retraction. -/
theorem closedPositiveUnitLift_iff_squareRoot (γ : unitInterval → PeriodTorus L) :
    HasClosedPositiveUnitLift L χ γ ↔ HasClosedMultiplierSquareRootLift L χ γ := by
  constructor
  · rintro ⟨g,hg,hclosed⟩
    let h : C(unitInterval,MultiplierSquareRootCover L χ) :=
      ⟨multiplierPositiveNormalize L χ ∘ g,
        (multiplierPositiveNormalize_continuous L χ).comp g.continuous⟩
    exact ⟨h,hg,congrArg (multiplierPositiveNormalize L χ) hclosed⟩
  · rintro ⟨g,hg,hclosed⟩
    let h : C(unitInterval,MultiplierPositiveUnit L χ) :=
      ⟨multiplierSquareRootPositive L χ ∘ g,
        (multiplierSquareRootPositive_continuous L χ).comp g.continuous⟩
    exact ⟨h,hg,congrArg (multiplierSquareRootPositive L χ) hclosed⟩

/-- For any loop with a continuous plane lift, the paper's actual
positive-unit-vector lift exists precisely when the lattice character vanishes
on its endpoint displacement. This is a statement about genuine bundle maps. -/
theorem closedPositiveUnitLift_iff_character
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1) :
    HasClosedPositiveUnitLift L χ γ ↔ χ ν=0 := by
  rw [closedPositiveUnitLift_iff_squareRoot]
  constructor
  · rintro ⟨g,hg,hclosed⟩
    have hb : multiplierSquareRootProjection L χ (g 0)=periodTorusProjection L z :=
      (congrFun hg 0).trans γ.source
    obtain ⟨a,ha⟩ := multiplierSquareRoot_fiber_rep L χ z (g 0) hb
    have hm := multiplierSquareRoot_monodromy_of_lift L χ z γ f hf h0 ν h1 a
    rw [(multiplierSquareRootProjection_isCoveringMap L χ).monodromy_eq_apply_one hg ha] at hm
    have he := (multiplierSquareRootPlane_fiber_injective L χ z) ((hm.symm.trans hclosed).trans ha)
    exact sub_eq_self.mp he
  · intro hχ
    let g : C(unitInterval,MultiplierSquareRootCover L χ) :=
      ⟨fun s => latticeSignToSquareRoot L χ (latticeSignCoverMk L χ (f s,0)),
        (latticeSignToSquareRoot_continuous L χ).comp
          (QuotientAddGroup.continuous_mk.comp (f.continuous.prodMk continuous_const))⟩
    refine ⟨g,?_,?_⟩
    · funext s
      exact congrFun hf s
    · change multiplierSquareRootPlane L χ (f 1,0)=multiplierSquareRootPlane L χ (f 0,0)
      rw [h1,h0,multiplierSquareRootPlane_translate,hχ,sub_zero]

/-- A literal positivity test for each of the two geometric generator paths. -/
theorem closedPositiveUnitLift_generator (i : Fin 2) :
    HasClosedPositiveUnitLift L χ ((puncturedTorusGeneratorLoop L i).map continuous_subtype_val) ↔
      χ (periodGeneratorPeriod L i)=0 := by
  let f : C(unitInterval,ℂ) := ⟨fun s => periodBasisLine L i s,
    (continuous_subtype_val.comp (puncturedBasisLine_continuous L i)).comp continuous_subtype_val⟩
  have h0 : f 0=periodBasisLine L 0 0 := by simp [f,periodBasisLine]
  have h1 : f 1=periodBasisLine L 0 0+(periodGeneratorPeriod L i).1 := by
    simp [f,periodBasisLine,periodGeneratorPeriod_val]
  exact closedPositiveUnitLift_iff_character L χ (periodBasisLine L 0 0)
    ((puncturedTorusGeneratorLoop L i).map continuous_subtype_val) f rfl h0
    (periodGeneratorPeriod L i) h1

theorem integerMultiplierPositiveUnitLift_generator (m : ℤ) (i : Fin 2) :
    HasClosedPositiveUnitLift L (latticeSpinParity L m)
      ((puncturedTorusGeneratorLoop L i).map continuous_subtype_val) ↔ i=0 ∨ Even m := by
  rw [closedPositiveUnitLift_generator,latticeSpinParity_generator]
  by_cases hi : i=0 <;> simp [hi,ZMod.intCast_eq_zero_iff_even]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierPositiveNormalize_continuous
#print axioms TwoAxisHelicoid.Paper.multiplierPositiveNormalize_retract

#print axioms TwoAxisHelicoid.Paper.closedPositiveUnitLift_iff_character
#print axioms TwoAxisHelicoid.Paper.integerMultiplierPositiveUnitLift_generator
