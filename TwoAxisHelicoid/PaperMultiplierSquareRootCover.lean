import TwoAxisHelicoid.PaperMultiplierQuotient
import TwoAxisHelicoid.PaperMultiplierCotangentSquare

/-! The genuine square-root-of-dz cover of the multiplier spin line.
This identifies an actual level set of the cotangent-valued μ with the
previous lattice sign cover, rather than identifying parity encodings by name.
The general homology quadratic form and Arf index theorem remain separate. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

abbrev ComplexSquareOne := {z : ℂ // z^2=1}

theorem paritySign_injective : Function.Injective paritySign := by
  intro a b h
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rfl
  · norm_num [paritySign_zero,paritySign_one] at h
  · norm_num [paritySign_zero,paritySign_one] at h
  · rfl

def complexSquareOneEquiv : ZMod 2 ≃ ComplexSquareOne :=
  Equiv.ofBijective (fun a => ⟨paritySign a,paritySign_sq a⟩) ⟨
    fun a b h => paritySign_injective (congrArg Subtype.val h),by
      rintro ⟨z,hz⟩
      rcases sq_eq_one_iff.mp hz with rfl | rfl
      · exact ⟨0,Subtype.ext paritySign_zero⟩
      · exact ⟨1,Subtype.ext paritySign_one⟩⟩

instance complexSquareOneFinite : Finite ComplexSquareOne :=
  Finite.of_surjective complexSquareOneEquiv complexSquareOneEquiv.surjective

def complexSquareOneHomeomorph : ZMod 2 ≃ₜ ComplexSquareOne where
  toEquiv := complexSquareOneEquiv
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

theorem complexSquareOneEquiv_symm_value (z : ComplexSquareOne) :
    paritySign (complexSquareOneEquiv.symm z)=z.1 :=
  congrArg Subtype.val (complexSquareOneEquiv.apply_symm_apply z)

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

/-- An actual subspace of the line bundle, not a separate formal double
cover. The defining equation is proved equivalent to μ(v)=dz below. -/
abbrev MultiplierSquareRootCover :=
  {v : (analyticMultiplierBundleCore L χ).TotalSpace // (show ℂ from v.2)^2=1}

def multiplierSquareRootProjection (v : MultiplierSquareRootCover L χ) : PeriodTorus L := v.1.1

theorem multiplier_square_one_iff_cotangent
    (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (show ℂ from v.2)^2=1 ↔
      multiplierSpinCotangentMap L χ v=(⟨v.1,ContinuousLinearMap.id ℂ ℂ⟩ : TorusCotangentTotal L) := by
  constructor
  · intro h
    change (⟨v.1,(show ℂ from v.2)^2 • ContinuousLinearMap.id ℂ ℂ⟩ : TorusCotangentTotal L)=_
    rw [h,one_smul]
  · intro h
    have he := congrArg (fun q : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from q.2) 1) h
    change (show ℂ from v.2)^2*1=1 at he
    simpa only [mul_one] using he

def multiplierSquareRootPlane (p : ℂ × ZMod 2) : MultiplierSquareRootCover L χ :=
  ⟨multiplierPlaneToBundle L χ (p.1,paritySign p.2),by
    change (show ℂ from (multiplierQuotientEquiv L χ
      (multiplierQuotientMk L χ (p.1,paritySign p.2))).2)^2=1
    rw [multiplierQuotientEquiv_mk_square,paritySign_sq]⟩

theorem multiplierSquareRootPlane_respects (p q : ℂ × ZMod 2)
    (h : latticeSignCoverMk L χ p=latticeSignCoverMk L χ q) :
    multiplierSquareRootPlane L χ p=multiplierSquareRootPlane L χ q := by
  obtain ⟨ν,hz,hσ⟩ := (latticeSignCoverMk_eq L χ p q).mp h
  have hz' : p.1=q.1+ν.1 := by rw [← hz]; ring
  have hσ' : p.2=q.2+χ ν := by rw [← hσ]; ring
  have he : (p.1,paritySign p.2)=multiplierQuotientAction L χ ν (q.1,paritySign q.2) := by
    refine Prod.ext hz' ?_
    change paritySign p.2=paritySign (χ ν)*paritySign q.2
    rw [hσ',paritySign_add,mul_comm]
  apply Subtype.ext
  change multiplierPlaneToBundle L χ (p.1,paritySign p.2)=multiplierPlaneToBundle L χ (q.1,paritySign q.2)
  rw [he,multiplierPlaneToBundle_action]

def latticeSignToSquareRoot : LatticeSignCover L χ → MultiplierSquareRootCover L χ :=
  Quotient.lift (multiplierSquareRootPlane L χ)
    (fun p q h => multiplierSquareRootPlane_respects L χ p q (Quotient.sound h))

@[simp] theorem latticeSignToSquareRoot_mk (p : ℂ × ZMod 2) :
    latticeSignToSquareRoot L χ (latticeSignCoverMk L χ p)=multiplierSquareRootPlane L χ p := rfl

theorem latticeSignToSquareRoot_projection (e : LatticeSignCover L χ) :
    multiplierSquareRootProjection L χ (latticeSignToSquareRoot L χ e)=latticeSignCoverProjection L χ e := by
  induction e using Quotient.inductionOn with | h p => rfl

theorem latticeSignToSquareRoot_injective : Function.Injective (latticeSignToSquareRoot L χ) := by
  intro e f
  induction e using Quotient.inductionOn with | h p =>
    induction f using Quotient.inductionOn with | h q =>
      intro h
      have hb := congrArg Subtype.val h
      obtain ⟨ν,he⟩ := (multiplierPlaneToBundle_eq_iff L χ (p.1,paritySign p.2) (q.1,paritySign q.2)).mp hb
      have hz : q.1=p.1+ν.1 := congrArg Prod.fst he
      have hs : q.2=χ ν+p.2 := paritySign_injective (by
        rw [paritySign_add]
        exact congrArg Prod.snd he)
      symm
      apply (latticeSignCoverMk_eq L χ q p).mpr
      refine ⟨ν,?_,?_⟩
      · rw [hz]; ring
      · rw [hs]; ring

def multiplierSquareRootLocalSign (i : PeriodTorus L) (v : MultiplierSquareRootCover L χ) :
    ComplexSquareOne :=
  ⟨(((analyticMultiplierBundleCore L χ).localTriv i v.1).2 : ℂ),
    (multiplier_bundle_local_square L χ i v.1).trans v.2⟩

/-- Inverse in a specified local plane chart. -/
def squareRootToLatticeSignLocal (i : PeriodTorus L) (v : MultiplierSquareRootCover L χ) :
    LatticeSignCover L χ :=
  latticeSignCoverMk L χ (multiplierChartLift L i v.1.1,
    complexSquareOneEquiv.symm (multiplierSquareRootLocalSign L χ i v))

theorem latticeSignToSquareRoot_local_rightInverse (i : PeriodTorus L)
    (v : MultiplierSquareRootCover L χ) :
    latticeSignToSquareRoot L χ (squareRootToLatticeSignLocal L χ i v)=v := by
  apply Subtype.ext
  change multiplierPlaneToBundle L χ (multiplierChartLift L i v.1.1,
    paritySign (complexSquareOneEquiv.symm (multiplierSquareRootLocalSign L χ i v)))=v.1
  rw [complexSquareOneEquiv_symm_value]
  have he := congrArg (multiplierQuotientToBundle L χ) (multiplierBundleToQuotient_local L χ i v.1)
  exact he.trans (multiplierQuotientToBundle_rightInverse L χ v.1)

def squareRootToLatticeSign (v : MultiplierSquareRootCover L χ) : LatticeSignCover L χ :=
  squareRootToLatticeSignLocal L χ v.1.1 v

def multiplierSquareRootEquiv : LatticeSignCover L χ ≃ MultiplierSquareRootCover L χ where
  toFun := latticeSignToSquareRoot L χ
  invFun := squareRootToLatticeSign L χ
  right_inv v := latticeSignToSquareRoot_local_rightInverse L χ v.1.1 v
  left_inv _e := latticeSignToSquareRoot_injective L χ
    (latticeSignToSquareRoot_local_rightInverse L χ _ _)

theorem squareRootToLatticeSign_eq_local (i : PeriodTorus L) (v : MultiplierSquareRootCover L χ) :
    squareRootToLatticeSign L χ v=squareRootToLatticeSignLocal L χ i v := by
  apply latticeSignToSquareRoot_injective L χ
  rw [latticeSignToSquareRoot_local_rightInverse]
  exact latticeSignToSquareRoot_local_rightInverse L χ _ v



theorem latticeSignToSquareRoot_continuous : Continuous (latticeSignToSquareRoot L χ) := by
  have hs : Continuous (paritySign : ZMod 2 → ℂ) := continuous_of_discreteTopology
  have hp : Continuous (multiplierSquareRootPlane L χ) :=
    ((multiplierPlaneToBundle_analytic L χ).continuous.comp
      (continuous_fst.prodMk (hs.comp continuous_snd))).subtype_mk _
  exact hp.quotient_lift _

theorem squareRootToLatticeSign_continuous : Continuous (squareRootToLatticeSign L χ) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hp : ContinuousAt (fun w : MultiplierSquareRootCover L χ => w.1.1) v :=
    ((FiberBundle.continuous_proj ℂ (analyticMultiplierBundleCore L χ).Fiber).comp
      continuous_subtype_val).continuousAt
  have hb : ContinuousAt (fun w : MultiplierSquareRootCover L χ =>
      multiplierChartLift L v.1.1 w.1.1) v :=
    ContinuousAt.comp (f := fun w : MultiplierSquareRootCover L χ => w.1.1)
      (multiplierChartLift_continuousAt L (mem_chart_source ℂ v.1.1)) hp
  have hv : v.1∈((analyticMultiplierBundleCore L χ).localTriv v.1.1).source :=
    mem_chart_source ℂ v.1.1
  have hc : ContinuousAt (fun w : MultiplierSquareRootCover L χ =>
      (analyticMultiplierBundleCore L χ).localTriv v.1.1 w.1) v :=
    (((analyticMultiplierBundleCore L χ).localTriv v.1.1).toOpenPartialHomeomorph.continuousAt hv).comp
      continuous_subtype_val.continuousAt
  have hs : ContinuousAt (multiplierSquareRootLocalSign L χ v.1.1) v :=
    IsInducing.subtypeVal.continuousAt_iff.mpr hc.snd
  have ht := complexSquareOneHomeomorph.symm.continuous.continuousAt.comp hs
  have hg : ContinuousAt (squareRootToLatticeSignLocal L χ v.1.1) v :=
    QuotientAddGroup.continuous_mk.continuousAt.comp (hb.prodMk ht)
  apply hg.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun w => squareRootToLatticeSign_eq_local L χ v.1.1 w

/-- A homeomorphism of actual total spaces, preserving the covering maps.
The right side is the literal μ=dz locus in the analytic multiplier line. -/
def multiplierSquareRootHomeomorph : LatticeSignCover L χ ≃ₜ MultiplierSquareRootCover L χ where
  toEquiv := multiplierSquareRootEquiv L χ
  continuous_toFun := latticeSignToSquareRoot_continuous L χ
  continuous_invFun := squareRootToLatticeSign_continuous L χ

theorem multiplierSquareRootProjection_isCoveringMap :
    IsCoveringMap (multiplierSquareRootProjection L χ) := by
  have h := (latticeSignCoverProjection_isCoveringMap L χ).comp_homeomorph
    (multiplierSquareRootHomeomorph L χ).symm
  have he : latticeSignCoverProjection L χ ∘ (multiplierSquareRootHomeomorph L χ).symm =
      multiplierSquareRootProjection L χ := by
    funext v
    exact (latticeSignToSquareRoot_projection L χ _).symm.trans
      (congrArg (multiplierSquareRootProjection L χ)
        ((multiplierSquareRootHomeomorph L χ).apply_symm_apply v))
  rwa [he] at h

/-- On this double cover the actual cotangent form evaluates positively
on the global unit vector in the genuine quotient-torus tangent space. -/
theorem multiplierSquareRoot_mu_unit (v : MultiplierSquareRootCover L χ) :
    (multiplierSpinCotangentMap L χ v.1).2 (show TangentSpace 𝓘(ℂ) v.1.1 from (1 : ℂ))=1 := by
  change (show ℂ from v.1.2)^2*1=1
  rw [v.2,mul_one]



abbrev LiteralMultiplierSquareRootCover :=
  {q : MultiplierQuotient L χ //
    (show ℂ from (multiplierQuotientEquiv L χ q).2)^2=1}

/-- This is the same double cover in the paper's literal action quotient. -/
def literalMultiplierSquareRootHomeomorph :
    LiteralMultiplierSquareRootCover L χ ≃ₜ MultiplierSquareRootCover L χ :=
  (multiplierQuotientHomeomorph L χ).subtype (fun _ => Iff.rfl)

def multiplierSquareRootDeck : MultiplierSquareRootCover L χ ≃ₜ MultiplierSquareRootCover L χ :=
  (multiplierSquareRootHomeomorph L χ).symm.trans
    ((latticeSignCoverDeck L χ).trans (multiplierSquareRootHomeomorph L χ))

theorem multiplierSquareRootDeck_plane (z : ℂ) (a : ZMod 2) :
    multiplierSquareRootDeck L χ (multiplierSquareRootPlane L χ (z,a))=
      multiplierSquareRootPlane L χ (z,a+1) := by
  change (multiplierSquareRootHomeomorph L χ)
    (latticeSignCoverDeck L χ ((multiplierSquareRootHomeomorph L χ).symm
      ((multiplierSquareRootHomeomorph L χ) (latticeSignCoverMk L χ (z,a)))))=_
  rw [Homeomorph.symm_apply_apply,latticeSignCoverDeck_mk]
  rfl

/-- The topological deck involution is precisely multiplication by -1
in the actual line fiber, as required for a spin square-root cover. -/
theorem multiplierSquareRootDeck_neg (v : MultiplierSquareRootCover L χ) :
    (multiplierSquareRootDeck L χ v).1=
      (⟨v.1.1,-v.1.2⟩ : (analyticMultiplierBundleCore L χ).TotalSpace) := by
  obtain ⟨e,rfl⟩ := (multiplierSquareRootHomeomorph L χ).surjective v
  obtain ⟨⟨z,a⟩,rfl⟩ := Quotient.exists_rep e
  change (multiplierSquareRootDeck L χ (multiplierSquareRootPlane L χ (z,a))).1=_
  rw [multiplierSquareRootDeck_plane]
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
  change (periodTorusProjection L z,
    paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*paritySign (a+1))=
    (periodTorusProjection L z,-(paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*paritySign a))
  rw [paritySign_add,paritySign_one]
  congr 1
  ring

@[simp] theorem multiplierSquareRootProjection_plane (p : ℂ × ZMod 2) :
    multiplierSquareRootProjection L χ (multiplierSquareRootPlane L χ p)=periodTorusProjection L p.1 := rfl

theorem multiplierSquareRootPlane_translate (z : ℂ) (a : ZMod 2) (ν : L.lattice) :
    multiplierSquareRootPlane L χ (z+ν.1,a)=multiplierSquareRootPlane L χ (z,a-χ ν) :=
  congrArg (latticeSignToSquareRoot L χ) (latticeSignCoverMk_translate L χ z a ν)

theorem multiplierSquareRootPlane_fiber_injective (z : ℂ) :
    Function.Injective (fun a : ZMod 2 => multiplierSquareRootPlane L χ (z,a)) := by
  intro a b h
  exact latticeSignCoverMk_fiber_injective L χ z
    (latticeSignToSquareRoot_injective L χ h)

/-- Actual monodromy of μ=dz square roots along every loop with a given
continuous plane lift. The endpoint sign is computed, not postulated. -/
theorem multiplierSquareRoot_monodromy_of_lift
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1) (a : ZMod 2) :
    ((multiplierSquareRootProjection_isCoveringMap L χ).monodromy (.mk γ)
      ⟨multiplierSquareRootPlane L χ (z,a),rfl⟩).1=
        multiplierSquareRootPlane L χ (z,a-χ ν) := by
  let g : C(unitInterval,MultiplierSquareRootCover L χ) :=
    ⟨fun s => latticeSignToSquareRoot L χ (latticeSignCoverMk L χ (f s,a)),
      (latticeSignToSquareRoot_continuous L χ).comp
        (QuotientAddGroup.continuous_mk.comp (f.continuous.prodMk continuous_const))⟩
  have hpg : multiplierSquareRootProjection L χ ∘ g=γ := by
    funext s
    exact congrFun hf s
  have hg0 : g 0=multiplierSquareRootPlane L χ (z,a) := by
    change multiplierSquareRootPlane L χ (f 0,a)=_
    rw [h0]
  rw [(multiplierSquareRootProjection_isCoveringMap L χ).monodromy_eq_apply_one hpg hg0]
  change multiplierSquareRootPlane L χ (f 1,a)=_
  rw [h1,multiplierSquareRootPlane_translate]

theorem multiplierSquareRoot_generator_monodromy (i : Fin 2) (a : ZMod 2) :
    ((multiplierSquareRootProjection_isCoveringMap L χ).monodromy (periodTorusGeneratorClass L i).asHom
      ⟨multiplierSquareRootPlane L χ (periodBasisLine L 0 0,a),rfl⟩).1=
      multiplierSquareRootPlane L χ (periodBasisLine L 0 0,a-χ (periodGeneratorPeriod L i)) := by
  let f : C(unitInterval,ℂ) := ⟨fun s => periodBasisLine L i s,
    (continuous_subtype_val.comp (puncturedBasisLine_continuous L i)).comp continuous_subtype_val⟩
  have h0 : f 0=periodBasisLine L 0 0 := by simp [f,periodBasisLine]
  have h1 : f 1=periodBasisLine L 0 0+(periodGeneratorPeriod L i).1 := by
    simp [f,periodBasisLine,periodGeneratorPeriod_val]
  exact multiplierSquareRoot_monodromy_of_lift L χ (periodBasisLine L 0 0)
    ((puncturedTorusGeneratorLoop L i).map continuous_subtype_val) f rfl h0
    (periodGeneratorPeriod L i) h1 a

theorem multiplierSquareRoot_generator_closes_iff (i : Fin 2) (a : ZMod 2) :
    ((multiplierSquareRootProjection_isCoveringMap L χ).monodromy (periodTorusGeneratorClass L i).asHom
      ⟨multiplierSquareRootPlane L χ (periodBasisLine L 0 0,a),rfl⟩).1=
      multiplierSquareRootPlane L χ (periodBasisLine L 0 0,a) ↔ χ (periodGeneratorPeriod L i)=0 := by
  rw [multiplierSquareRoot_generator_monodromy,(multiplierSquareRootPlane_fiber_injective L χ _).eq_iff]
  exact sub_eq_self

/-- For the paper's integer character the first generator closes, while
the second closes exactly when m is even, on the actual μ=dz double cover. -/
theorem integerMultiplierSquareRoot_generator_closes (m : ℤ) (i : Fin 2) (a : ZMod 2) :
    ((multiplierSquareRootProjection_isCoveringMap L (latticeSpinParity L m)).monodromy
      (periodTorusGeneratorClass L i).asHom
      ⟨multiplierSquareRootPlane L (latticeSpinParity L m) (periodBasisLine L 0 0,a),rfl⟩).1=
      multiplierSquareRootPlane L (latticeSpinParity L m) (periodBasisLine L 0 0,a) ↔
        i=0 ∨ Even m := by
  rw [multiplierSquareRoot_generator_closes_iff,latticeSpinParity_generator]
  by_cases hi : i=0 <;> simp [hi,ZMod.intCast_eq_zero_iff_even]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierSquareRootEquiv
#print axioms TwoAxisHelicoid.Paper.multiplier_square_one_iff_cotangent

#print axioms TwoAxisHelicoid.Paper.multiplierSquareRootHomeomorph
#print axioms TwoAxisHelicoid.Paper.multiplierSquareRootProjection_isCoveringMap

#print axioms TwoAxisHelicoid.Paper.multiplierSquareRoot_monodromy_of_lift
#print axioms TwoAxisHelicoid.Paper.integerMultiplierSquareRoot_generator_closes
