import TwoAxisHelicoid.PaperMultiplierPositiveLift

/-! The old compact spin-frame bundle is homeomorphic over the actual torus
to the unit circle subbundle of the literal analytic multiplier line. Its
Spin(2) square projection is the actual cotangent-valued μ in dz coordinates.
This is a total-space topology statement, strengthening the former set-level
fiberwise equivalence. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

abbrev MultiplierUnitCircleBundle :=
  {v : (analyticMultiplierBundleCore L χ).TotalSpace // ‖(show ℂ from v.2)‖=1}

theorem latticeSignToSquareRoot_deck (e : LatticeSignCover L χ) :
    (latticeSignToSquareRoot L χ (latticeSignCoverDeck L χ e)).1=
      (⟨(latticeSignToSquareRoot L χ e).1.1,-(latticeSignToSquareRoot L χ e).1.2⟩ :
        (analyticMultiplierBundleCore L χ).TotalSpace) := by
  have h := multiplierSquareRootDeck_neg L χ (latticeSignToSquareRoot L χ e)
  change ((multiplierSquareRootHomeomorph L χ)
    (latticeSignCoverDeck L χ ((multiplierSquareRootHomeomorph L χ).symm
      ((multiplierSquareRootHomeomorph L χ) e)))).1=_ at h
  rw [Homeomorph.symm_apply_apply] at h
  exact h

def spinPairToUnitCircle (p : LatticeSignCover L χ × Circle) : MultiplierUnitCircleBundle L χ :=
  ⟨multiplierFiberScale L χ ((p.2 : ℂ),(latticeSignToSquareRoot L χ p.1).1),by
    change ‖(p.2 : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ p.1).1.2)‖=1
    rw [norm_mul,Circle.norm_coe,one_mul]
    exact Complex.norm_eq_one_of_pow_eq_one (latticeSignToSquareRoot L χ p.1).2 (by decide : 2≠0)⟩

theorem spinPairToUnitCircle_diagonal (e : LatticeSignCover L χ) (u : Circle) :
    spinPairToUnitCircle L χ (latticeSignCoverDeck L χ e,-u)=spinPairToUnitCircle L χ (e,u) := by
  apply Subtype.ext
  change multiplierFiberScale L χ ((-u : Circle),_)=multiplierFiberScale L χ ((u : ℂ),_)
  rw [latticeSignToSquareRoot_deck]
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
  change (_,(-(u : ℂ))*(-(show ℂ from (latticeSignToSquareRoot L χ e).1.2)))=
    (_,(u : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ e).1.2))
  rw [neg_mul_neg]
  rfl

def compactSpinToUnitCircle : CompactMultiplierSpinBundle L χ → MultiplierUnitCircleBundle L χ :=
  Quotient.lift (spinPairToUnitCircle L χ) (by
    rintro x y (rfl | rfl)
    · rfl
    · exact spinPairToUnitCircle_diagonal L χ y.1 y.2)

@[simp] theorem compactSpinToUnitCircle_mk (e : LatticeSignCover L χ) (u : Circle) :
    compactSpinToUnitCircle L χ (Quotient.mk _ (e,u))=spinPairToUnitCircle L χ (e,u) := rfl

theorem compactSpinToUnitCircle_base (s : CompactMultiplierSpinBundle L χ) :
    (compactSpinToUnitCircle L χ s).1.1=(compactMultiplierSpinProjection L χ s).1 := by
  obtain ⟨⟨e,u⟩,rfl⟩ := Quotient.exists_rep s
  exact latticeSignToSquareRoot_projection L χ e

theorem compactSpinToUnitCircle_plane (z : ℂ) (a : ZMod 2) (u : Circle) :
    (compactSpinToUnitCircle L χ (Quotient.mk _ (latticeSignCoverMk L χ (z,a),u))).1=
      multiplierPlaneToBundle L χ (z,paritySign a*(u : ℂ)) := by
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
  change (_, (u : ℂ)*(paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*paritySign a))=
    (_,paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*(paritySign a*(u : ℂ)))
  congr 1
  ring

theorem compactSpinToUnitCircle_injective : Function.Injective (compactSpinToUnitCircle L χ) := by
  intro s t h
  obtain ⟨⟨e,u⟩,rfl⟩ := Quotient.exists_rep s
  obtain ⟨⟨f,v⟩,rfl⟩ := Quotient.exists_rep t
  have hb : latticeSignCoverProjection L χ e=latticeSignCoverProjection L χ f :=
    (compactSpinToUnitCircle_base L χ _).symm.trans
      ((congrArg (fun x : MultiplierUnitCircleBundle L χ => x.1.1) h).trans
        (compactSpinToUnitCircle_base L χ _))
  have hn : (show ℂ from (latticeSignToSquareRoot L χ f).1.2)≠0 := by
    intro he
    have hz := (latticeSignToSquareRoot L χ f).2
    rw [he,zero_pow (by decide : 2≠0)] at hz
    exact zero_ne_one hz
  rcases (latticeSignCoverProjection_fibers L χ e f).mp hb with he | he
  · subst e
    have hc := congrArg (fun x : MultiplierUnitCircleBundle L χ => (show ℂ from x.1.2)) h
    change (u : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ f).1.2)=
      (v : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ f).1.2) at hc
    have hu : u=v := Circle.ext (mul_right_cancel₀ hn hc)
    rw [hu]
  · subst e
    have hc := congrArg Subtype.val h
    change multiplierFiberScale L χ ((u : ℂ),(latticeSignToSquareRoot L χ (latticeSignCoverDeck L χ f)).1)=
      multiplierFiberScale L χ ((v : ℂ),(latticeSignToSquareRoot L χ f).1) at hc
    rw [latticeSignToSquareRoot_deck] at hc
    have hv := congrArg (fun x : (analyticMultiplierBundleCore L χ).TotalSpace => (show ℂ from x.2)) hc
    change (u : ℂ)*(-(show ℂ from (latticeSignToSquareRoot L χ f).1.2))=
      (v : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ f).1.2) at hv
    have huv : u=-v := by
      apply Circle.ext
      have hh := mul_right_cancel₀ hn (show (-(u : ℂ))*(show ℂ from (latticeSignToSquareRoot L χ f).1.2)=
          (v : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ f).1.2) by
            calc
              (-(u : ℂ))*(show ℂ from (latticeSignToSquareRoot L χ f).1.2)=
                  (u : ℂ)*(-(show ℂ from (latticeSignToSquareRoot L χ f).1.2)) := by ring
              _=_ := hv)
      change (u : ℂ)=-(v : ℂ)
      exact (neg_eq_iff_eq_neg.mp hh)
    exact Quotient.sound (Or.inr (Prod.ext rfl huv))

def unitCircleChartValue (i : PeriodTorus L) (v : MultiplierUnitCircleBundle L χ) : Circle :=
  ⟨((analyticMultiplierBundleCore L χ).localTriv i v.1).2,by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖paritySign (χ (multiplierChartShift L v.1.1 i v.1.1))*(show ℂ from v.1.2)‖=1
    rw [norm_mul,v.2,mul_one]
    exact Complex.norm_eq_one_of_pow_eq_one (paritySign_sq _) (by decide : 2≠0)⟩

def unitCircleToCompactSpinLocal (i : PeriodTorus L) (v : MultiplierUnitCircleBundle L χ) :
    CompactMultiplierSpinBundle L χ :=
  Quotient.mk _ (latticeSignCoverMk L χ (multiplierChartLift L i v.1.1,0),unitCircleChartValue L χ i v)

theorem compactSpinToUnitCircle_local_rightInverse (i : PeriodTorus L) (v : MultiplierUnitCircleBundle L χ) :
    compactSpinToUnitCircle L χ (unitCircleToCompactSpinLocal L χ i v)=v := by
  apply Subtype.ext
  rw [unitCircleToCompactSpinLocal,compactSpinToUnitCircle_plane,paritySign_zero,one_mul]
  have h := congrArg (multiplierQuotientToBundle L χ) (multiplierBundleToQuotient_local L χ i v.1)
  rw [multiplierQuotientToBundle_rightInverse] at h
  exact h

def unitCircleToCompactSpin (v : MultiplierUnitCircleBundle L χ) : CompactMultiplierSpinBundle L χ :=
  unitCircleToCompactSpinLocal L χ v.1.1 v

def compactSpinUnitCircleEquiv : CompactMultiplierSpinBundle L χ ≃ MultiplierUnitCircleBundle L χ where
  toFun := compactSpinToUnitCircle L χ
  invFun := unitCircleToCompactSpin L χ
  left_inv _s := compactSpinToUnitCircle_injective L χ (compactSpinToUnitCircle_local_rightInverse L χ _ _)
  right_inv := fun v => compactSpinToUnitCircle_local_rightInverse L χ _ v

theorem unitCircleToCompactSpin_eq_local (i : PeriodTorus L) (v : MultiplierUnitCircleBundle L χ) :
    unitCircleToCompactSpin L χ v=unitCircleToCompactSpinLocal L χ i v := by
  apply compactSpinToUnitCircle_injective L χ
  exact (compactSpinToUnitCircle_local_rightInverse L χ _ v).trans
    (compactSpinToUnitCircle_local_rightInverse L χ i v).symm

theorem compactSpinToUnitCircle_continuous : Continuous (compactSpinToUnitCircle L χ) := by
  have hp : Continuous (spinPairToUnitCircle L χ) :=
    ((multiplierFiberScale_continuous L χ).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp ((latticeSignToSquareRoot_continuous L χ).comp continuous_fst)))).subtype_mk _
  exact hp.quotient_lift _

theorem unitCircleToCompactSpin_continuous : Continuous (unitCircleToCompactSpin L χ) := by
  rw [continuous_iff_continuousAt]
  intro v
  have hp : ContinuousAt (fun w : MultiplierUnitCircleBundle L χ => w.1.1) v :=
    ((FiberBundle.continuous_proj ℂ (analyticMultiplierBundleCore L χ).Fiber).comp
      continuous_subtype_val).continuousAt
  have hb : ContinuousAt (fun w : MultiplierUnitCircleBundle L χ =>
      multiplierChartLift L v.1.1 w.1.1) v :=
    ContinuousAt.comp (f := fun w : MultiplierUnitCircleBundle L χ => w.1.1)
      (multiplierChartLift_continuousAt L (mem_chart_source ℂ v.1.1)) hp
  have hv : v.1∈((analyticMultiplierBundleCore L χ).localTriv v.1.1).source := mem_chart_source ℂ v.1.1
  have hc : ContinuousAt (fun w : MultiplierUnitCircleBundle L χ =>
      (analyticMultiplierBundleCore L χ).localTriv v.1.1 w.1) v :=
    (((analyticMultiplierBundleCore L χ).localTriv v.1.1).toOpenPartialHomeomorph.continuousAt hv).comp
      continuous_subtype_val.continuousAt
  have hu : ContinuousAt (unitCircleChartValue L χ v.1.1) v :=
    IsInducing.subtypeVal.continuousAt_iff.mpr hc.snd
  have hl : ContinuousAt (unitCircleToCompactSpinLocal L χ v.1.1) v :=
    continuous_quotient_mk'.continuousAt.comp
      ((QuotientAddGroup.continuous_mk.continuousAt.comp (hb.prodMk continuousAt_const)).prodMk hu)
  apply hl.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun w => unitCircleToCompactSpin_eq_local L χ v.1.1 w

/-- A genuine total-space homeomorphism preserving the torus base. -/
def compactSpinUnitCircleHomeomorph : CompactMultiplierSpinBundle L χ ≃ₜ MultiplierUnitCircleBundle L χ where
  toEquiv := compactSpinUnitCircleEquiv L χ
  continuous_toFun := compactSpinToUnitCircle_continuous L χ
  continuous_invFun := unitCircleToCompactSpin_continuous L χ


/-- The square projection of the actual unit line, in the globally
justified dz trivialization of the genuine cotangent bundle. -/
def multiplierUnitSquareProjection (v : MultiplierUnitCircleBundle L χ) : PeriodTorus L × Circle :=
  (v.1.1,⟨(show ℂ from v.1.2)^2,mem_sphere_zero_iff_norm.mpr (by rw [norm_pow,v.2,one_pow])⟩)

theorem compactSpinUnitCircleHomeomorph_square (s : CompactMultiplierSpinBundle L χ) :
    multiplierUnitSquareProjection L χ (compactSpinUnitCircleHomeomorph L χ s)=
      compactMultiplierSpinProjection L χ s := by
  obtain ⟨⟨e,u⟩,rfl⟩ := Quotient.exists_rep s
  apply Prod.ext
  · exact latticeSignToSquareRoot_projection L χ e
  · apply Circle.ext
    change ((u : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ e).1.2))^2=(u^2 : Circle)
    rw [mul_pow,(latticeSignToSquareRoot L χ e).2,mul_one,Circle.coe_pow]

/-- Thus the associated spin-frame square is literally the actual μ. -/
theorem compactSpinUnitCircleHomeomorph_mu (s : CompactMultiplierSpinBundle L χ) :
    multiplierSpinCotangentMap L χ (compactSpinUnitCircleHomeomorph L χ s).1=
      (⟨(compactMultiplierSpinProjection L χ s).1,
        ((compactMultiplierSpinProjection L χ s).2 : ℂ) • ContinuousLinearMap.id ℂ ℂ⟩ : TorusCotangentTotal L) := by
  have h := compactSpinUnitCircleHomeomorph_square L χ s
  have hb := congrArg Prod.fst h
  have hc := congrArg (fun p : PeriodTorus L × Circle => (p.2 : ℂ)) h
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) (ℂ →L[ℂ] ℂ)).injective
  exact Prod.ext hb (congrArg (fun a : ℂ => a • ContinuousLinearMap.id ℂ ℂ) hc)

theorem multiplierUnitSquareProjection_isCoveringMap : IsCoveringMap (multiplierUnitSquareProjection L χ) := by
  have h := (compactMultiplierSpinProjection_isCoveringMap L χ).comp_homeomorph
    (compactSpinUnitCircleHomeomorph L χ).symm
  have he : compactMultiplierSpinProjection L χ ∘ (compactSpinUnitCircleHomeomorph L χ).symm=
      multiplierUnitSquareProjection L χ := by
    funext v
    exact (compactSpinUnitCircleHomeomorph_square L χ _).symm.trans
      (congrArg (multiplierUnitSquareProjection L χ) ((compactSpinUnitCircleHomeomorph L χ).apply_symm_apply v))
  rwa [he] at h

def multiplierUnitCirclePhase (u : Circle) (v : MultiplierUnitCircleBundle L χ) : MultiplierUnitCircleBundle L χ :=
  ⟨multiplierFiberScale L χ ((u : ℂ),v.1),by
    change ‖(u : ℂ)*(show ℂ from v.1.2)‖=1
    rw [norm_mul,Circle.norm_coe,v.2,one_mul]⟩

/-- Compatibility with the actual complex-linear circle action, rather
than an arbitrary homeomorphism of total spaces. -/
theorem compactSpinUnitCircleHomeomorph_phase (u : Circle) (s : CompactMultiplierSpinBundle L χ) :
    compactSpinUnitCircleHomeomorph L χ
      (associatedSpinPhase (latticeSignCoverDeck L χ) (latticeSignCoverDeck_involutive L χ) u s)=
      multiplierUnitCirclePhase L χ u (compactSpinUnitCircleHomeomorph L χ s) := by
  obtain ⟨⟨e,v⟩,rfl⟩ := Quotient.exists_rep s
  apply Subtype.ext
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
  change (_,((u*v : Circle) : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ e).1.2))=
    (_,(u : ℂ)*((v : ℂ)*(show ℂ from (latticeSignToSquareRoot L χ e).1.2)))
  rw [Circle.coe_mul,mul_assoc]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compactSpinUnitCircleHomeomorph

#print axioms TwoAxisHelicoid.Paper.compactSpinUnitCircleHomeomorph_mu
#print axioms TwoAxisHelicoid.Paper.multiplierUnitSquareProjection_isCoveringMap
#print axioms TwoAxisHelicoid.Paper.compactSpinUnitCircleHomeomorph_phase
