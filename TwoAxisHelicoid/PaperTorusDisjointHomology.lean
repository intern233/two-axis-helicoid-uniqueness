import TwoAxisHelicoid.PaperTorusHomologyQuadratic
import TwoAxisHelicoid.PaperSpinHomologyTurning
import TwoAxisHelicoid.DisjointTorusCurvePeriods

/-! The genuine singular-H₁ alternating pairing vanishes for disjoint actual
continuous torus curves. The planar periodic lifts are obtained from the
covering map in the final corollary, not imposed as geometric hypotheses. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology
set_option maxHeartbeats 1600000
variable (L : PeriodPair)

theorem latticeCoordinates_basis_repr (ν : L.lattice) :
    L.basis.repr ν.1 0=((L.latticeEquivProd ν).1 : ℝ) ∧
      L.basis.repr ν.1 1=((L.latticeEquivProd ν).2 : ℝ) := by
  have hv : ν=(L.latticeEquivProd ν).1 • periodGeneratorPeriod L 0+
      (L.latticeEquivProd ν).2 • periodGeneratorPeriod L 1 := by
    apply L.latticeEquivProd.injective
    simp [periodGeneratorPeriod]
  have hc : ν.1=((L.latticeEquivProd ν).1 : ℝ) • L.basis 0+
      ((L.latticeEquivProd ν).2 : ℝ) • L.basis 1 := by
    have h := congrArg (fun w : L.lattice => w.1) hv
    change ν.1=(L.latticeEquivProd ν).1 • (periodGeneratorPeriod L 0).1+
      (L.latticeEquivProd ν).2 • (periodGeneratorPeriod L 1).1 at h
    simpa only [periodGeneratorPeriod_val,Int.cast_smul_eq_zsmul] using h
  rw [hc]
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,
    Module.Basis.repr_self_apply,smul_eq_mul]
  norm_num

theorem dependent_lattice_periods_pairing_zero (ν η : L.lattice)
    (hd : ¬LinearIndependent ℝ ![ν.1,η.1]) :
    torusIntersectionModTwo
      (((L.latticeEquivProd ν).1 : ZMod 2),((L.latticeEquivProd ν).2 : ZMod 2))
      (((L.latticeEquivProd η).1 : ZMod 2),((L.latticeEquivProd η).2 : ZMod 2))=0 := by
  have hn := latticeCoordinates_basis_repr L ν
  have he := latticeCoordinates_basis_repr L η
  have hr : ((L.latticeEquivProd ν).1 : ℝ)*(L.latticeEquivProd η).2-
      ((L.latticeEquivProd ν).2 : ℝ)*(L.latticeEquivProd η).1=0 := by
    by_cases hz : η.1=0
    · have h0 := he.1
      have h1 := he.2
      rw [hz] at h0 h1
      simp only [map_zero,Finsupp.zero_apply] at h0 h1
      rw [← h0,← h1]
      ring
    · rw [linearIndependent_fin2] at hd
      push Not at hd
      obtain ⟨r,heq⟩ := hd hz
      change r • η.1=ν.1 at heq
      have h0 := congrArg (fun z : ℂ => L.basis.repr z 0) heq
      have h1 := congrArg (fun z : ℂ => L.basis.repr z 1) heq
      simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,hn.1,hn.2,he.1,he.2] at h0 h1
      rw [← h0,← h1]
      ring
  have hi : (L.latticeEquivProd ν).1*(L.latticeEquivProd η).2-
      (L.latticeEquivProd ν).2*(L.latticeEquivProd η).1=0 := by exact_mod_cast hr
  have hm : ((L.latticeEquivProd ν).1 : ZMod 2)*(L.latticeEquivProd η).2-
      ((L.latticeEquivProd ν).2 : ZMod 2)*(L.latticeEquivProd η).1=0 := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_zero] using congrArg (fun n : ℤ => (n : ZMod 2)) hi
  unfold torusIntersectionModTwo
  simpa only [ZMod.neg_eq_self_mod_two,sub_eq_add_neg] using hm

theorem periodicPlaneCurveLoop_coordinates (ξ : ℝ → ℂ) (hξ : Continuous ξ)
    (ν : L.lattice) (hp : ∀ t,ξ (t+1)=ξ t+ν.1) :
    torusSingularH1Equiv L (torusLoopHomologyClass L (periodicPlaneCurveLoop L ξ hξ ν hp))=
      (((L.latticeEquivProd ν).1 : ZMod 2),((L.latticeEquivProd ν).2 : ZMod 2)) := by
  apply Prod.ext
  all_goals
    change singularHomologyCharacter L _ (torusLoopHomologyClass L _) = _
    rw [periodicPlaneCurveLoop_character]
    simp [latticeCharacterFromPair]

theorem disjoint_periodic_torus_curves_homology_pairing_zero
    (u v : OrientationCircle → PeriodTorus L) (hd : Disjoint (range u) (range v))
    (ξ η : ℝ → ℂ) (hξ : Continuous ξ) (hη : Continuous η)
    (pξ : ∀ t,periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t,periodTorusProjection L (η t)=v (t : OrientationCircle))
    (ν ω : L.lattice) (sξ : ∀ t,ξ (t+1)=ξ t+ν.1) (sη : ∀ t,η (t+1)=η t+ω.1) :
    torusHomologyIntersectionCoordinates L
      (torusLoopHomologyClass L (periodicPlaneCurveLoop L ξ hξ ν sξ))
      (torusLoopHomologyClass L (periodicPlaneCurveLoop L η hη ω sη))=0 := by
  unfold torusHomologyIntersectionCoordinates
  rw [periodicPlaneCurveLoop_coordinates,periodicPlaneCurveLoop_coordinates]
  exact dependent_lattice_periods_pairing_zero L ν ω
    (disjoint_torus_curves_periods_dependent L u v hd ξ η hξ hη pξ pη ν.1 ω.1 sξ sη)


theorem torusLoopHomologyClass_congr {x y : PeriodTorus L}
    (γ : Path x x) (δ : Path y y) (h : ∀ s,γ s=δ s) :
    torusLoopHomologyClass L γ=torusLoopHomologyClass L δ := by
  have hxy : x=y := γ.source.symm.trans ((h 0).trans δ.source)
  subst y
  exact congrArg (torusLoopHomologyClass L) (Path.ext (funext h))

def torusOrientationCircleLoop (u : C(OrientationCircle,PeriodTorus L)) : Path (u 0) (u 0) where
  toFun s := u (s.1 : OrientationCircle)
  continuous_toFun := u.continuous.comp
    (QuotientAddGroup.continuous_mk.comp continuous_subtype_val)
  source' := by simp
  target' := by simp [AddCircle.coe_period]

def torusCircleHomologyClass (u : C(OrientationCircle,PeriodTorus L)) : torusSingularH1 L :=
  torusLoopHomologyClass L (torusOrientationCircleLoop L u)

/-- No regularity, injectivity, transverse-representative, period, or
covering-lift input is required: disjoint actual continuous circles have
zero pairing in genuine singular H₁ of the actual quotient torus. -/
theorem disjoint_torus_circles_homology_pairing_zero
    (u v : C(OrientationCircle,PeriodTorus L)) (hd : Disjoint (range u) (range v)) :
    torusHomologyIntersectionCoordinates L (torusCircleHomologyClass L u)
      (torusCircleHomologyClass L v)=0 := by
  obtain ⟨ξ,hξ,pξ,ν,hν,sξ⟩ := continuous_torus_orientation_circle_period L u
  obtain ⟨η,hη,pη,ω,hω,sη⟩ := continuous_torus_orientation_circle_period L v
  have hu : torusCircleHomologyClass L u=
      torusLoopHomologyClass L (periodicPlaneCurveLoop L ξ hξ ⟨ν,hν⟩ sξ) :=
    torusLoopHomologyClass_congr L _ _ (fun s => (pξ s.1).symm)
  have hv : torusCircleHomologyClass L v=
      torusLoopHomologyClass L (periodicPlaneCurveLoop L η hη ⟨ω,hω⟩ sη) :=
    torusLoopHomologyClass_congr L _ _ (fun s => (pη s.1).symm)
  rw [hu,hv]
  exact disjoint_periodic_torus_curves_homology_pairing_zero L u v hd
    ξ η hξ hη pξ pη ⟨ν,hν⟩ ⟨ω,hω⟩ sξ sη

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disjoint_periodic_torus_curves_homology_pairing_zero

#print axioms TwoAxisHelicoid.Paper.disjoint_torus_circles_homology_pairing_zero
