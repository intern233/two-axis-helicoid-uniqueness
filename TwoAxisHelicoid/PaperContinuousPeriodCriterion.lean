import TwoAxisHelicoid.PaperContinuousKernelPeriods
import TwoAxisHelicoid.FullTorusHorizontalPeriods
import TwoAxisHelicoid.CoordinateDataSymmetry

/-!
# Proposition 9.8 for all continuous closed curves

The actual holomorphic coordinate primitives are constructed independently of
any period-vanishing hypothesis. Continuous integrals are their endpoint
differences on continuous lifts; the theorem quantifies over every such lift.
All three coordinate periods, including height, are covered.
-/
namespace TwoAxisHelicoid
open Complex Set
open scoped Topology
attribute [local irreducible] coordinateData

private theorem coordinate_complex_primitive_exists {t : ℝ} (ht : 0<t) (a c : ℝ) (j : Fin 3) :
    ∃ F : ℂ → ℂ,∀ z∉(rhombicPeriodPair t ht).lattice,
      HasDerivAt F (coordinateData t a c ht z j) z :=
  periodic_coefficient_unrestricted_complex_primitive ht
    (fun _ hz => ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (coordinateData_analyticAt ht hz))
    (fun z ω hω => congrFun (coordinateData_add_lattice ht z ⟨ω,hω⟩) j)

/-- Each actual coordinate form has a genuine complex primitive on the full
punctured covering plane before the period equation is imposed. -/
noncomputable def paperCoordinatePrimitive (t a c : ℝ) (ht : 0<t) (j : Fin 3) : ℂ → ℂ :=
  (coordinate_complex_primitive_exists ht a c j).choose

theorem paperCoordinatePrimitive_hasDerivAt {t : ℝ} (ht : 0<t) (a c : ℝ) (j : Fin 3)
    {z : ℂ} (hz : z∉(rhombicPeriodPair t ht).lattice) :
    HasDerivAt (paperCoordinatePrimitive t a c ht j) (coordinateData t a c ht z j) z :=
  (coordinate_complex_primitive_exists ht a c j).choose_spec z hz

/-- Every continuous loop in the actual punctured torus, with every continuous
plane lift and all three actual coordinate integrals. -/
def AllContinuousCoordinatePeriodsVanish (t a c : ℝ) (ht : 0<t) : Prop :=
  ∀ q : PeriodTorus (rhombicPeriodPair t ht),∀ γ : Path q q,
    (∀ s,γ s≠0) → ∀ f : C(unitInterval,ℂ),
      periodTorusProjection (rhombicPeriodPair t ht) ∘ f=γ → ∀ j : Fin 3,
      (paperCoordinatePrimitive t a c ht j (f 1)-paperCoordinatePrimitive t a c ht j (f 0)).re=0

private theorem coordinate_real_complex_constant {t a c : ℝ} (ht : 0<t)
    {X : ℂ → Fin 3 → ℝ} (hX : HasTwoAxisHelicoidCoordinateDifferential X t a c ht) (j : Fin 3) :
    ∃ b : ℝ,∀ z∉(rhombicPeriodPair t ht).lattice,
      X z j=(paperCoordinatePrimitive t a c ht j z).re+b := by
  have hd z hz : HasFDerivAt (fun w => (paperCoordinatePrimitive t a c ht j w).re)
      (realCoefficientDerivative (coordinateData t a c ht z j)) z :=
    Complex.reCLM.hasFDerivAt.comp z
      ((paperCoordinatePrimitive_hasDerivAt ht a c j hz).hasFDerivAt.restrictScalars ℝ)
  exact (rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.exists_eq_add_of_fderiv_eq
    (rhombic_punctured_plane_isConnected ht).2
    (fun z hz => (actual_coordinate_primitive_component ht hX hz j).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(actual_coordinate_primitive_component ht hX hz j).fderiv,(hd z hz).fderiv])

private theorem piecewise_endpoints {Ω : Set ℂ} {x y : ℂ} (p : PiecewiseComplexPath Ω x y) :
    x∈Ω ∧ y∈Ω := by
  induction p with
  | refl _ hx => exact ⟨hx,hx⟩
  | arc a => exact ⟨a.stays ⟨le_rfl,a.ordered⟩,a.stays ⟨a.ordered,le_rfl⟩⟩
  | trans _ _ h₁ h₂ => exact ⟨h₁.1,h₂.2⟩

/-- Full continuous-loop criterion, with independent parameters on the
vertical solution locus. No piecewise differentiability is assumed. -/
theorem all_continuous_coordinate_periods_iff {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (hG : thetaG t a=0) :
    AllContinuousCoordinatePeriodsVanish t a c ht ↔ thetaHorizontalPeriod t a=0 := by
  let L := rhombicPeriodPair t ht
  constructor
  · intro h
    apply (all_horizontal_path_periods_iff ht ha hc hG).mp
    intro x y p hxy j _
    obtain ⟨hx,hy⟩ := piecewise_endpoints p
    have paths := L.isClosed_lattice.isOpen_compl.isConnected_iff_isPathConnected.mp
      (rhombic_punctured_plane_isConnected ht)
    let d := (paths.joinedIn x hx y hy).somePath
    have dm (s : unitInterval) : d s∉L.lattice := (paths.joinedIn x hx y hy).somePath_mem s
    let γ : Path (periodTorusProjection L x) (periodTorusProjection L x) :=
      (d.map (f:=periodTorusProjection L) QuotientAddGroup.continuous_mk).cast rfl hxy
    have outside (s : unitInterval) : γ s≠0 := by
      change periodTorusProjection L (d s)≠0
      exact fun e => dm s ((periodTorusProjection_eq_zero L _).mp e)
    have hp := h (periodTorusProjection L x) γ outside d.toContinuousMap rfl j
    change (paperCoordinatePrimitive t a c ht j (d 1)-paperCoordinatePrimitive t a c ht j (d 0)).re=0 at hp
    rw [d.source,d.target] at hp
    have form : ContinuousOn (fun z => coordinateData t a c ht z j) (L.lattice:Set ℂ)ᶜ := by
      intro z hz
      exact (((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (coordinateData_analyticAt ht hz)).continuousAt.continuousWithinAt
    rw [p.integral_eq_sub form (fun _ hz => paperCoordinatePrimitive_hasDerivAt ht a c j hz)]
    exact hp
  · intro hH q γ hγ f hf j
    obtain ⟨X,hX,hper⟩ := (actual_global_primitive_exists_iff ht ha hc).mpr ⟨hG,hH⟩
    obtain ⟨b,hb⟩ := coordinate_real_complex_constant ht hX j
    have off (s : unitInterval) : f s∉L.lattice := by
      intro hs
      apply hγ s
      rw [← congrFun hf s]
      exact (periodTorusProjection_eq_zero L _).mpr hs
    have ends : periodTorusProjection L (f 0)=periodTorusProjection L (f 1) := by
      exact (congrFun hf 0).trans (γ.source.trans (γ.target.symm.trans (congrFun hf 1).symm))
    have equal := congrFun (hper (f 0) (f 1-f 0) ((periodTorusProjection_eq_iff L _ _).mp ends)) j
    rw [add_sub_cancel,hb _ (off 1),hb _ (off 0)] at equal
    rw [Complex.sub_re]
    linarith

/-- Literal Proposition 9.8 after substituting the actual vertical root. -/
theorem paper_proposition_9_8_continuous {t c : ℝ}
    (ht : t∈Ioo (0:ℝ) ellipticVerticalUpper) (hc : c≠0) :
    AllContinuousCoordinatePeriodsVanish t (verticalA t) c ht.1 ↔ originalPeriodAlong t=0 := by
  rw [all_continuous_coordinate_periods_iff ht.1 (verticalA_spec ht).1 hc (verticalA_spec ht).2,
    originalPeriodAlong_eq_actual ht]
  rfl

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.paperCoordinatePrimitive_hasDerivAt
#print axioms TwoAxisHelicoid.all_continuous_coordinate_periods_iff
#print axioms TwoAxisHelicoid.paper_proposition_9_8_continuous
