import TwoAxisHelicoid.PaperSpinDualTransitionTests
import TwoAxisHelicoid.ComplexCurveStokesOverlap
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E) (i j : P.points)
variable (v : ℂ → ℂ) (sm : ContDiff ℝ ∞ v) (sp : HasCompactSupport v) (core : tsupport v ⊆ spinDualPlaneOverlap P i j)

theorem spinDbarSwitchTest_sameForm :
    spinLocalizedDbarForm P i v sm.continuous (subset_closure.trans (core.trans (spinDualPlaneOverlap_subset P i j))) =
    spinLocalizedDbarForm P j (spinSwitchTest P i j v) (spinSwitchTest_smooth P i j v sm sp core).continuous (spinSwitchTest_supported P i j v core) := by
  classical
  apply Subtype.ext
  funext k
  apply ContinuousMap.ext
  intro x
  let w := spinSwitchTest P i j v
  change spinDbarPushCoeff (E:=E) i.val k.val (fun (_ : Unit) z=>v z) () x.val =
    spinDbarPushCoeff (E:=E) j.val k.val (fun (_ : Unit) z=>w z) () x.val
  by_cases xj : x.val∈spinLocalChartDomain E j.val
  · unfold spinDbarPushCoeff
    dsimp only
    rw [ite_eq_left xj,show w (chartAt ℂ j.val x.val)=_ from spinSwitchTest_at P i j v xj]
    unfold spinDbarPushCoeff
    split_ifs with xi
    · rw [←mul_assoc,spinDbarCoefficientTransition_comp E k.val j.val i.val x.val (P.inside k x.property) xj xi]
    · rw [mul_zero]
  · unfold spinDbarPushCoeff
    rw [ite_eq_right xj]
    split_ifs with xi
    · apply mul_eq_zero_of_right
      by_contra nz
      have info := (spinDualPlaneOverlap_char P i j (core (subset_closure nz))).2.2
      rw [(chartAt ℂ i.val).left_inv xi.1] at info
      exact xj (P.inside j (interior_subset info))
    · rfl

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDualPlaneOverlap_image :
    ((chartAt ℂ i.val).symm.trans (chartAt ℂ j.val)) '' spinDualPlaneOverlap P i j = spinDualPlaneOverlap P j i := by
  let c := chartAt ℂ i.val
  let d := chartAt ℂ j.val
  ext z
  constructor
  · rintro ⟨w,hw,hz⟩
    have info := (spinDualPlaneOverlap_char P i j hw).2
    exact ⟨c.symm w,⟨info.2,info.1⟩,hz⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨c y,⟨y,⟨hy.2,hy.1⟩,rfl⟩,congrArg d (c.left_inv (P.inside i (interior_subset hy.2)).1)⟩

/-- The scalar density in chart j, written with its real two-dimensional
Jacobian and the Dolbeault transition in chart i. -/
def spinPulledDualDensity (L : spinDbarBanachSections P →L[ℂ] ℂ) (z : ℂ) : ℂ :=
  let c := chartAt ℂ i.val
  let d := chartAt ℂ j.val
  let t := c.symm.trans d
  (‖deriv t z‖^2:ℝ) • (spinDbarCoefficientTransition E j.val i.val (c.symm z)*spinDualDensity P j L (t z))

include sm sp core in
theorem spinDualDensity_test_integral_eq (L : spinDbarBanachSections P →L[ℂ] ℂ)
    (ann : ∀ s : spinAtlasSmoothSections E,L (spinDbarOriginal E P s)=0) :
    (∫ z : ℂ,v z*spinDualDensity P i L z) = ∫ z,v z*spinPulledDualDensity P i j L z := by
  let c := chartAt ℂ i.val
  let d := chartAt ℂ j.val
  let t := c.symm.trans d
  let W := spinDualPlaneOverlap P i j
  let w := spinSwitchTest P i j v
  have wo := spinDualPlaneOverlap_open P i j
  have incl : W⊆t.source := by
    intro z hz
    have info := spinDualPlaneOverlap_char P i j hz
    exact ⟨info.1,(P.inside j (interior_subset info.2.2)).1⟩
  have analytic (z : ℂ) (hz : z∈W) := (complexAtlas_realized_transition
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) i.val) (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) j.val) (incl hz)).analyticAt
  have eq := congrArg L (spinDbarSwitchTest_sameForm P i j v sm sp core)
  rw [originalSpinCurve_local_annihilator_pairing P i v sm _ L ann,
    originalSpinCurve_local_annihilator_pairing P j w (spinSwitchTest_smooth P i j v sm sp core) _ L ann] at eq
  rw [eq]
  have vw : Function.support w ⊆ t '' W := by
    rw [show t '' W=spinDualPlaneOverlap P j i from spinDualPlaneOverlap_image P i j]
    exact (spinSwitchTest_support P i j v).trans (spinSwitchTest_transported_core P i j v core)
  calc
    _ = ∫ z in t '' W,w z*spinDualDensity P j L z := by
      symm;apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z out;rw [Function.notMem_support.mp (fun h=>out (vw h)),zero_mul]
    _ = ∫ z in W,v z*spinPulledDualDensity P i j L z := by
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume wo.measurableSet
        (fun z hz=>((analytic z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
        (t.injOn.mono incl)]
      apply setIntegral_congr_fun wo.measurableSet
      intro z hz
      have point := hz
      obtain ⟨y,hy,hz'⟩ := hz
      have yi := P.inside i (interior_subset hy.1)
      have yj := P.inside j (interior_subset hy.2)
      have tzy : t z=d y := hz' ▸ congrArg d (c.left_inv yi.1)
      have sw := spinSwitchTest_at P i j v yj
      simp only [spinDbarPushCoeff,ite_eq_left yi] at sw
      have jac := holomorphic_real_jacobian (analytic z point).differentiableAt
      change |(fderiv ℝ t z).det| • (w (t z)*spinDualDensity P j L (t z))=_
      rw [jac,abs_of_nonneg (sq_nonneg _)]
      unfold spinPulledDualDensity
      change _ = v z * ( (‖deriv t z‖^2:ℝ) • (spinDbarCoefficientTransition E j.val i.val (c.symm z)*spinDualDensity P j L (t z)) )
      rw [tzy,show w (d y)=_ from sw,←hz',c.left_inv yi.1]
      simp only [Complex.real_smul]
      ring
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z out;rw [Function.notMem_support.mp (fun h=>out (core (subset_closure h))),zero_mul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDualDensity_test_integral_eq
