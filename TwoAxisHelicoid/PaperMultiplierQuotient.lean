import TwoAxisHelicoid.MultiplierAnalyticBundle
import TwoAxisHelicoid.MultiplierCanonicalSquare
import Mathlib.Algebra.Module.TransferInstance

/-! The literal quotient (ℂ × ℂ)/Λ with multiplier action.  The orbit
relation is proved to be exactly equality in the actual analytic multiplier
bundle, not assumed as an additional identification. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def multiplierPlaneShift (i : PeriodTorus L) (z : ℂ) : L.lattice :=
  ⟨multiplierChartLift L i (periodTorusProjection L z)-z,
    QuotientAddGroup.eq_iff_sub_mem.mp (multiplierChartLift_proj L i _)⟩

theorem multiplierPlaneShift_add (i : PeriodTorus L) (z : ℂ) (ν : L.lattice) :
    multiplierPlaneShift L i (z+ν.1) = multiplierPlaneShift L i z-ν := by
  apply Subtype.ext
  change multiplierChartLift L i (periodTorusProjection L (z+ν.1))-(z+ν.1) = _
  rw [periodTorusProjection_add_lattice L z ν.1 ν.2]
  change _ = (multiplierChartLift L i (periodTorusProjection L z)-z)-ν.1
  ring

theorem multiplier_parity_neg (a : ZMod 2) : paritySign (-a)=paritySign a := by
  rcases zmod_two_cases a with rfl | rfl
  · simp
  · congr 1

/-- The precise action appearing in Definition-Proposition 8.5. -/
def multiplierQuotientAction (ν : L.lattice) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1+ν.1,paritySign (χ ν)*p.2)

theorem multiplierQuotientAction_zero (p : ℂ × ℂ) :
    multiplierQuotientAction L χ 0 p=p := by
  simp [multiplierQuotientAction,paritySign_zero]

theorem multiplierQuotientAction_add (ν η : L.lattice) (p : ℂ × ℂ) :
    multiplierQuotientAction L χ (ν+η) p =
      multiplierQuotientAction L χ ν (multiplierQuotientAction L χ η p) := by
  ext <;> simp [multiplierQuotientAction,paritySign_add] <;> ring

/-- The coefficient in the chosen bundle fiber is obtained by moving the
plane representative to the chosen lift of its actual quotient base point. -/
def multiplierPlaneToBundle (p : ℂ × ℂ) : (analyticMultiplierBundleCore L χ).TotalSpace :=
  ⟨periodTorusProjection L p.1,
    paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1))*p.2⟩

theorem multiplierPlaneToBundle_action (ν : L.lattice) (p : ℂ × ℂ) :
    multiplierPlaneToBundle L χ (multiplierQuotientAction L χ ν p) =
      multiplierPlaneToBundle L χ p := by
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
  change (periodTorusProjection L (p.1+ν.1),
    paritySign (χ (multiplierPlaneShift L (periodTorusProjection L (p.1+ν.1)) (p.1+ν.1)))*
      (paritySign (χ ν)*p.2)) = _
  rw [periodTorusProjection_add_lattice L p.1 ν.1 ν.2,multiplierPlaneShift_add]
  change (periodTorusProjection L p.1,
    paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1-ν))*
      (paritySign (χ ν)*p.2)) =
    (periodTorusProjection L p.1,
      paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1))*p.2)
  simp only [sub_eq_add_neg,map_add,map_neg,paritySign_add,multiplier_parity_neg]
  refine Prod.ext rfl ?_
  change (paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1))*
    paritySign (χ ν))*(paritySign (χ ν)*p.2) =
    paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1))*p.2
  linear_combination paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1))*p.2*
    paritySign_sq (χ ν)

theorem multiplierPlaneToBundle_same_base_injective (z : ℂ) :
    Function.Injective (fun w : ℂ => multiplierPlaneToBundle L χ (z,w)) := by
  intro v w h
  have he := congrArg (fun p : (analyticMultiplierBundleCore L χ).TotalSpace => (show ℂ from p.2)) h
  change paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*v =
    paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*w at he
  have hn : paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z)) ≠ 0 := by
    intro hh
    have sq := paritySign_sq (χ (multiplierPlaneShift L (periodTorusProjection L z) z))
    rw [hh] at sq
    norm_num at sq
  exact mul_left_cancel₀ hn he

theorem multiplierPlaneToBundle_eq_iff (p q : ℂ × ℂ) :
    multiplierPlaneToBundle L χ p = multiplierPlaneToBundle L χ q ↔
      ∃ ν : L.lattice, q=multiplierQuotientAction L χ ν p := by
  constructor
  · intro h
    have base : periodTorusProjection L q.1=periodTorusProjection L p.1 :=
      (congrArg Bundle.TotalSpace.proj h).symm
    let ν : L.lattice := ⟨q.1-p.1,QuotientAddGroup.eq_iff_sub_mem.mp base⟩
    have hz : p.1+ν.1=q.1 := by dsimp [ν]; ring
    refine ⟨ν,Prod.ext hz.symm ?_⟩
    have he := (multiplierPlaneToBundle_action L χ ν p).trans h
    change multiplierPlaneToBundle L χ (p.1+ν.1,paritySign (χ ν)*p.2)=
      multiplierPlaneToBundle L χ (q.1,q.2) at he
    rw [hz] at he
    exact (multiplierPlaneToBundle_same_base_injective L χ q.1 he).symm
  · rintro ⟨ν,rfl⟩
    exact (multiplierPlaneToBundle_action L χ ν p).symm

/-- The actual orbit equivalence relation of the displayed lattice action. -/
def multiplierQuotientSetoid : Setoid (ℂ × ℂ) where
  r p q := ∃ ν : L.lattice, q=multiplierQuotientAction L χ ν p
  iseqv := {
    refl := fun p => (multiplierPlaneToBundle_eq_iff L χ p p).mp rfl
    symm := fun h => (multiplierPlaneToBundle_eq_iff L χ _ _).mp
      ((multiplierPlaneToBundle_eq_iff L χ _ _).mpr h).symm
    trans := fun h₁ h₂ => (multiplierPlaneToBundle_eq_iff L χ _ _).mp
      (((multiplierPlaneToBundle_eq_iff L χ _ _).mpr h₁).trans
       ((multiplierPlaneToBundle_eq_iff L χ _ _).mpr h₂)) }

abbrev MultiplierQuotient := Quotient (multiplierQuotientSetoid L χ)

def multiplierQuotientMk : ℂ × ℂ → MultiplierQuotient L χ := Quotient.mk _

def multiplierQuotientToBundle : MultiplierQuotient L χ → (analyticMultiplierBundleCore L χ).TotalSpace :=
  Quotient.lift (multiplierPlaneToBundle L χ)
    (fun p q h => (multiplierPlaneToBundle_eq_iff L χ p q).mpr h)

theorem multiplierQuotientToBundle_injective : Function.Injective (multiplierQuotientToBundle L χ) := by
  intro x y
  induction x using Quotient.inductionOn with | h p =>
    induction y using Quotient.inductionOn with | h q =>
      intro h
      exact Quotient.sound ((multiplierPlaneToBundle_eq_iff L χ p q).mp h)


theorem multiplierPlaneShift_chartLift (b : PeriodTorus L) :
    multiplierPlaneShift L b (multiplierChartLift L b b)=0 := by
  apply Subtype.ext
  change multiplierChartLift L b (periodTorusProjection L (multiplierChartLift L b b))-
    multiplierChartLift L b b=0
  rw [multiplierChartLift_proj,sub_self]

theorem multiplierPlaneToBundle_chartLift (b : PeriodTorus L) (w : ℂ) :
    multiplierPlaneToBundle L χ (multiplierChartLift L b b,w) =
      (⟨b,w⟩ : (analyticMultiplierBundleCore L χ).TotalSpace) := by
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
  change (periodTorusProjection L (multiplierChartLift L b b),
    paritySign (χ (multiplierPlaneShift L
      (periodTorusProjection L (multiplierChartLift L b b)) (multiplierChartLift L b b)))*w)=(b,w)
  rw [multiplierChartLift_proj,multiplierPlaneShift_chartLift,map_zero,paritySign_zero,one_mul]

/-- A quotient class is mapped back by any chart representative; this
particular choice merely makes the inverse a globally defined function. -/
def multiplierBundleToQuotient (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    MultiplierQuotient L χ :=
  multiplierQuotientMk L χ (multiplierChartLift L v.1 v.1,(show ℂ from v.2))

theorem multiplierQuotientToBundle_rightInverse :
    Function.RightInverse (multiplierBundleToQuotient L χ) (multiplierQuotientToBundle L χ) := by
  intro v
  exact multiplierPlaneToBundle_chartLift L χ v.1 v.2

/-- A genuine bijection from the action quotient to the existing analytic
bundle total space, with no unproved quotient-identification hypothesis. -/
def multiplierQuotientEquiv : MultiplierQuotient L χ ≃ (analyticMultiplierBundleCore L χ).TotalSpace where
  toFun := multiplierQuotientToBundle L χ
  invFun := multiplierBundleToQuotient L χ
  right_inv := multiplierQuotientToBundle_rightInverse L χ
  left_inv _x := multiplierQuotientToBundle_injective L χ (multiplierQuotientToBundle_rightInverse L χ _)

/-- The quotient bundle covers the original torus projection [z,w] ↦ [z]. -/
def multiplierQuotientProjection (v : MultiplierQuotient L χ) : PeriodTorus L :=
  (multiplierQuotientEquiv L χ v).1

@[simp] theorem multiplierQuotientProjection_mk (z w : ℂ) :
    multiplierQuotientProjection L χ (multiplierQuotientMk L χ (z,w))=periodTorusProjection L z := rfl

theorem multiplierQuotientEquiv_covers_identity (v : MultiplierQuotient L χ) :
    (multiplierQuotientEquiv L χ v).1=multiplierQuotientProjection L χ v := rfl

/-- Changing the representative changes the coordinate by precisely the
paper's sign character. -/
theorem multiplierQuotientMk_action (ν : L.lattice) (p : ℂ × ℂ) :
    multiplierQuotientMk L χ (multiplierQuotientAction L χ ν p)=multiplierQuotientMk L χ p := by
  symm
  exact Quotient.sound ⟨ν,rfl⟩

/-- The displayed quotient identification is fiberwise complex-linear in
plane representatives. -/
def multiplierQuotientCoordinateLinear (z : ℂ) :
    ℂ →ₗ[ℂ] (analyticMultiplierBundleCore L χ).Fiber (periodTorusProjection L z) where
  toFun w := (multiplierQuotientEquiv L χ (multiplierQuotientMk L χ (z,w))).2
  map_add' v w := by change _*(v+w)=_*v+_*w; ring
  map_smul' a v := by change _*(a*v)=a*(_*v); ring

theorem multiplierQuotientCoordinateLinear_apply (z w : ℂ) :
    multiplierQuotientCoordinateLinear L χ z w=
      paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*w := rfl

/-- Local bundle coordinates of the quotient class use the same chart lift
and multiplier as the literal quotient atlas. -/
theorem multiplierQuotient_localTriv (i : PeriodTorus L) (p : ℂ × ℂ) :
    (((analyticMultiplierBundleCore L χ).localTriv i (multiplierPlaneToBundle L χ p)).2 : ℂ) =
      paritySign (χ (multiplierPlaneShift L i p.1))*p.2 := by
  have shift : multiplierPlaneShift L i p.1 =
      multiplierChartShift L (periodTorusProjection L p.1) i (periodTorusProjection L p.1)+
        multiplierPlaneShift L (periodTorusProjection L p.1) p.1 := by
    apply Subtype.ext
    change _-_ = (_-_)+(_-_)
    ring
  change paritySign (χ (multiplierChartShift L (periodTorusProjection L p.1) i (periodTorusProjection L p.1)))*
    (paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1))*p.2)=_
  rw [shift,map_add,paritySign_add,mul_assoc]


/-- The chart lift has its actual local continuity; the arbitrary extension
outside the chosen chart is never treated as globally continuous. -/
theorem multiplierChartLift_continuousAt {i b : PeriodTorus L}
    (hb : b∈(chartAt ℂ i).source) : ContinuousAt (multiplierChartLift L i) b :=
  ((chartAt ℂ i).continuousAt hb).congr_of_eventuallyEq (multiplierChartLift_on_chart L hb)

theorem multiplierPlaneShift_eventually {i : PeriodTorus L} {z : ℂ}
    (hz : periodTorusProjection L z∈(chartAt ℂ i).source) :
    ∀ᶠ u in 𝓝 z, multiplierPlaneShift L i u=multiplierPlaneShift L i z := by
  have hc : ContinuousAt (multiplierPlaneShift L i) z :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (((multiplierChartLift_continuousAt L hz).comp
        (QuotientAddGroup.continuous_mk.continuousAt)).sub continuousAt_id)
  exact hc.eventually (isOpen_discrete ({multiplierPlaneShift L i z} : Set L.lattice) |>.mem_nhds rfl)

/-- The literal universal-cover map into the existing bundle is holomorphic.
Its chart expression is (z,w) ↦ ([z], χ(ω)w), with ω locally constant. -/
theorem multiplierPlaneToBundle_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω (multiplierPlaneToBundle L χ) := by
  intro p
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(period_torus_projection_complex_analytic L p.1).comp p contMDiffAt_fst,?_⟩
  change ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
    (fun q => (((analyticMultiplierBundleCore L χ).localTriv (periodTorusProjection L p.1)
      (multiplierPlaneToBundle L χ q)).2 : ℂ)) p
  have ha : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
      (fun q : ℂ × ℂ => paritySign (χ (multiplierPlaneShift L (periodTorusProjection L p.1) p.1))*q.2) p :=
    contMDiffAt_const.mul contMDiffAt_snd
  apply ha.congr_of_eventuallyEq
  have hh := continuous_fst.continuousAt.eventually
    (multiplierPlaneShift_eventually L (mem_chart_source ℂ (periodTorusProjection L p.1)))
  filter_upwards [hh] with q hq
  rw [multiplierQuotient_localTriv,hq]

theorem multiplierQuotientToBundle_continuous : Continuous (multiplierQuotientToBundle L χ) :=
  (multiplierPlaneToBundle_analytic L χ).continuous.quotient_lift _

/-- Any local plane trivialization gives exactly the same quotient class
as the globally chosen representative. -/
theorem multiplierBundleToQuotient_local (i : PeriodTorus L)
    (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    multiplierQuotientMk L χ (multiplierChartLift L i v.1,
      (((analyticMultiplierBundleCore L χ).localTriv i v).2 : ℂ)) =
        multiplierBundleToQuotient L χ v := by
  let ν := multiplierChartShift L v.1 i v.1
  have he : (multiplierChartLift L i v.1,
      (((analyticMultiplierBundleCore L χ).localTriv i v).2 : ℂ)) =
      multiplierQuotientAction L χ ν (multiplierChartLift L v.1 v.1,(show ℂ from v.2)) := by
    refine Prod.ext ?_ rfl
    change _=_+(_-_)
    ring
  rw [he,multiplierQuotientMk_action]
  rfl

theorem multiplierBundleToQuotient_continuous : Continuous (multiplierBundleToQuotient L χ) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hp : ContinuousAt (fun w : (analyticMultiplierBundleCore L χ).TotalSpace => w.1) v :=
    (FiberBundle.continuous_proj ℂ (analyticMultiplierBundleCore L χ).Fiber).continuousAt
  have hb := (multiplierChartLift_continuousAt L (mem_chart_source ℂ v.1)).comp hp
  have hv : v∈((analyticMultiplierBundleCore L χ).localTriv v.1).source :=
    mem_chart_source ℂ v.1
  have hf := (((analyticMultiplierBundleCore L χ).localTriv v.1).toOpenPartialHomeomorph.continuousAt hv).snd
  have hq : ContinuousAt (fun w : (analyticMultiplierBundleCore L χ).TotalSpace =>
      multiplierQuotientMk L χ (multiplierChartLift L v.1 w.1,
        (((analyticMultiplierBundleCore L χ).localTriv v.1 w).2 : ℂ))) v :=
    continuous_quotient_mk'.continuousAt.comp (hb.prodMk hf)
  apply hq.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun w => (multiplierBundleToQuotient_local L χ v.1 w).symm

/-- Homeomorphism for the actual quotient topology, covering the identity
on the compact torus and identified with the existing analytic sign bundle. -/
def multiplierQuotientHomeomorph : MultiplierQuotient L χ ≃ₜ (analyticMultiplierBundleCore L χ).TotalSpace where
  toEquiv := multiplierQuotientEquiv L χ
  continuous_toFun := multiplierQuotientToBundle_continuous L χ
  continuous_invFun := multiplierBundleToQuotient_continuous L χ


/-- The quotient atlas is the actual bundle atlas pulled back through the
proved quotient-topology homeomorphism. Its lifted formula is established
by `multiplierQuotient_localTriv`, so it has the paper's sign transitions. -/
instance multiplierQuotientChartedSpace : ChartedSpace (ModelProd ℂ ℂ) (MultiplierQuotient L χ) where
  atlas := (multiplierQuotientHomeomorph L χ).transOpenPartialHomeomorph ''
    atlas (ModelProd ℂ ℂ) (analyticMultiplierBundleCore L χ).TotalSpace
  chartAt v := (multiplierQuotientHomeomorph L χ).transOpenPartialHomeomorph
    (chartAt (ModelProd ℂ ℂ) (multiplierQuotientHomeomorph L χ v))
  mem_chart_source v := mem_chart_source (ModelProd ℂ ℂ) (multiplierQuotientHomeomorph L χ v)
  chart_mem_atlas _v := ⟨_,chart_mem_atlas (ModelProd ℂ ℂ) _,rfl⟩

instance multiplierQuotientComplexManifold :
    IsManifold (𝓘(ℂ).prod 𝓘(ℂ)) ω (MultiplierQuotient L χ) where
  compatible := by
    rintro e e' ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
    exact (contDiffGroupoid ω (𝓘(ℂ).prod 𝓘(ℂ))).compatible ha hb

/-- The identification is complex analytic in both directions in the
precise structure-groupoid sense; no extra regularity is postulated. -/
def multiplierQuotientAnalyticIsomorph :
    Structomorph (contDiffGroupoid ω (𝓘(ℂ).prod 𝓘(ℂ)))
      (MultiplierQuotient L χ) (analyticMultiplierBundleCore L χ).TotalSpace where
  toHomeomorph := multiplierQuotientHomeomorph L χ
  mem_groupoid := by
    rintro _ e' ⟨e,he,rfl⟩ he'
    rw [← Homeomorph.transOpenPartialHomeomorph_eq_trans,
      Homeomorph.transOpenPartialHomeomorph_symm_trans]
    exact (contDiffGroupoid ω (𝓘(ℂ).prod 𝓘(ℂ))).compatible he he'

abbrev MultiplierQuotientFiber (b : PeriodTorus L) :=
  {v : MultiplierQuotient L χ // multiplierQuotientProjection L χ v=b}

def multiplierQuotientFiberEquiv (b : PeriodTorus L) :
    MultiplierQuotientFiber L χ b ≃ (analyticMultiplierBundleCore L χ).Fiber b where
  toFun v := (show ℂ from (multiplierQuotientEquiv L χ v.1).2)
  invFun w := ⟨(multiplierQuotientEquiv L χ).symm ⟨b,w⟩,by
    change (multiplierQuotientEquiv L χ ((multiplierQuotientEquiv L χ).symm ⟨b,w⟩)).1=b
    rw [Equiv.apply_symm_apply]⟩
  left_inv v := by
    apply Subtype.ext
    apply (multiplierQuotientEquiv L χ).injective
    rw [Equiv.apply_symm_apply]
    apply (Bundle.TotalSpace.toProd (PeriodTorus L) ℂ).injective
    exact Prod.ext v.2.symm rfl
  right_inv w := by
    change (show ℂ from (multiplierQuotientEquiv L χ
      ((multiplierQuotientEquiv L χ).symm ⟨b,w⟩)).2)=w
    rw [Equiv.apply_symm_apply]

instance multiplierQuotientFiberAddCommGroup (b : PeriodTorus L) :
    AddCommGroup (MultiplierQuotientFiber L χ b) :=
  (multiplierQuotientFiberEquiv L χ b).addCommGroup

instance multiplierQuotientFiberModule (b : PeriodTorus L) :
    Module ℂ (MultiplierQuotientFiber L χ b) :=
  (multiplierQuotientFiberEquiv L χ b).addEquiv.module ℂ

/-- The homeomorphism on each actual quotient fiber is a complex-linear
isomorphism. Below we verify the usual representative formulas for the
transferred operations, so these are the literal quotient-line operations. -/
def multiplierQuotientFiberLinearEquiv (b : PeriodTorus L) :
    MultiplierQuotientFiber L χ b ≃ₗ[ℂ] (analyticMultiplierBundleCore L χ).Fiber b :=
  (multiplierQuotientFiberEquiv L χ b).addEquiv.linearEquiv ℂ

def multiplierQuotientFiberMk (z w : ℂ) :
    MultiplierQuotientFiber L χ (periodTorusProjection L z) :=
  ⟨multiplierQuotientMk L χ (z,w),rfl⟩

theorem multiplierQuotientFiberLinearEquiv_mk (z w : ℂ) :
    multiplierQuotientFiberLinearEquiv L χ _ (multiplierQuotientFiberMk L χ z w)=
      multiplierQuotientCoordinateLinear L χ z w := rfl

theorem multiplierQuotientFiberMk_add (z v w : ℂ) :
    multiplierQuotientFiberMk L χ z (v+w)=
      multiplierQuotientFiberMk L χ z v+multiplierQuotientFiberMk L χ z w := by
  apply (multiplierQuotientFiberLinearEquiv L χ _).injective
  rw [map_add,multiplierQuotientFiberLinearEquiv_mk,multiplierQuotientFiberLinearEquiv_mk,
    multiplierQuotientFiberLinearEquiv_mk,map_add]

theorem multiplierQuotientFiberMk_smul (z a v : ℂ) :
    multiplierQuotientFiberMk L χ z (a*v)=a • multiplierQuotientFiberMk L χ z v := by
  apply (multiplierQuotientFiberLinearEquiv L χ _).injective
  rw [map_smul,multiplierQuotientFiberLinearEquiv_mk,multiplierQuotientFiberLinearEquiv_mk]
  exact (multiplierQuotientCoordinateLinear L χ z).map_smul a v

/-- The literal action quotient fibers also identify with the pre-existing
odd-function description of the sign line, through the same bundle map. -/
def multiplierQuotientOddFiberLinearEquiv (b : PeriodTorus L) :
    MultiplierQuotientFiber L χ b ≃ₗ[ℂ] multiplierLineFiber L χ b :=
  (multiplierQuotientFiberLinearEquiv L χ b).trans (multiplierBundleFiberEquiv L χ b).symm


/-- On a literal quotient representative the coefficient square is exactly
w², allowing the actual cotangent-valued square map to descend verbatim. -/
theorem multiplierQuotientEquiv_mk_square (z w : ℂ) :
    (show ℂ from (multiplierQuotientEquiv L χ (multiplierQuotientMk L χ (z,w))).2)^2=w^2 := by
  change (paritySign (χ (multiplierPlaneShift L (periodTorusProjection L z) z))*w)^2=w^2
  rw [mul_pow,paritySign_sq,one_mul]


/-- The analytic isomorphism also has the standard ContMDiff interface. -/
theorem multiplierQuotientToBundle_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω (multiplierQuotientToBundle L χ) := by
  intro q
  let H := multiplierQuotientHomeomorph L χ
  let e := chartAt (ModelProd ℂ ℂ) (H q)
  have ht : e (H q)∈e.target := e.map_source (mem_chart_source _ _)
  have hd : ContDiffAt ℂ ω (fun y : ℂ × ℂ => (show ℂ × ℂ from e (e.symm y))) (show ℂ × ℂ from e (H q)) := by
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    exact e.right_inv hy
  apply contMDiffAt_iff.mpr
  refine ⟨H.continuous.continuousAt,?_⟩
  change ContDiffWithinAt ℂ ω
    (fun y => (𝓘(ℂ).prod 𝓘(ℂ)) (e (H (H.symm (e.symm ((𝓘(ℂ).prod 𝓘(ℂ)).symm y))))))
    (range (𝓘(ℂ).prod 𝓘(ℂ))) ((𝓘(ℂ).prod 𝓘(ℂ)) (e (H q)))
  simpa only [Homeomorph.apply_symm_apply,mfld_simps,Prod.map_id] using hd.contDiffWithinAt

theorem multiplierBundleToQuotient_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω (multiplierBundleToQuotient L χ) := by
  intro v
  let H := multiplierQuotientHomeomorph L χ
  let e := chartAt (ModelProd ℂ ℂ) v
  have ht : e v∈e.target := e.map_source (mem_chart_source _ _)
  have hd : ContDiffAt ℂ ω (fun y : ℂ × ℂ => (show ℂ × ℂ from e (e.symm y))) (show ℂ × ℂ from e v) := by
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    exact e.right_inv hy
  apply contMDiffAt_iff.mpr
  refine ⟨H.symm.continuous.continuousAt,?_⟩
  change ContDiffWithinAt ℂ ω
    (fun y => (𝓘(ℂ).prod 𝓘(ℂ))
      (chartAt (ModelProd ℂ ℂ) (H (H.symm v))
        (H (H.symm (e.symm ((𝓘(ℂ).prod 𝓘(ℂ)).symm y))))))
    (range (𝓘(ℂ).prod 𝓘(ℂ))) ((𝓘(ℂ).prod 𝓘(ℂ)) (e v))
  simpa only [Homeomorph.apply_symm_apply,mfld_simps,Prod.map_id] using hd.contDiffWithinAt

/-- Thus the actual quotient map itself is holomorphic, confirming that
the transported atlas is the holomorphic quotient atlas of the paper. -/
theorem multiplierQuotientMk_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω (multiplierQuotientMk L χ) := by
  have h := (multiplierBundleToQuotient_analytic L χ).comp (multiplierPlaneToBundle_analytic L χ)
  have he : multiplierBundleToQuotient L χ ∘ multiplierPlaneToBundle L χ = multiplierQuotientMk L χ := by
    funext p
    exact (multiplierQuotientEquiv L χ).symm_apply_apply (multiplierQuotientMk L χ p)
  rwa [he] at h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierPlaneToBundle_eq_iff

#print axioms TwoAxisHelicoid.Paper.multiplierPlaneToBundle_analytic
#print axioms TwoAxisHelicoid.Paper.multiplierQuotientHomeomorph

#print axioms TwoAxisHelicoid.Paper.multiplierQuotientAnalyticIsomorph
#print axioms TwoAxisHelicoid.Paper.multiplierQuotientOddFiberLinearEquiv

#print axioms TwoAxisHelicoid.Paper.multiplierQuotientMk_analytic
