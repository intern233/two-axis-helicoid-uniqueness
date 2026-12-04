import TwoAxisHelicoid.PaperSpinDualPairingOnOverlap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff ComplexConjugate

private theorem spinTestProduct_integrable {U : Set ℂ} (op : IsOpen U) {F : ℂ → ℂ} (cf : ContinuousOn F U)
    {g : ℂ → ℝ} (cg : Continuous g) (sp : HasCompactSupport g) (inc : tsupport g ⊆ U) :
    Integrable (fun z=>g z • F z) volume := by
  let v := fun z=>g z • F z
  have c : Continuous v := continuous_iff_continuousAt.mpr (fun z=>by
    by_cases hz : z∈U
    · exact cg.continuousAt.smul ((cf z hz).continuousAt (op.mem_nhds hz))
    · apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h=>hz (inc h))] with w hw
      change g w=0 at hw
      simp [v,hw])
  apply c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact sp ?_)
  intro x hx;apply subset_closure;exact fun no=>hx (by simp [v,no])

/-- Smooth tests on an open plane set detect its continuous complex density
pointwise, even when the two densities are uncontrolled outside that open set. -/
theorem spinDomainDensity_unique {U : Set ℂ} (op : IsOpen U) {F G : ℂ → ℂ}
    (cf : ContinuousOn F U) (cg : ContinuousOn G U)
    (tests : ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ z : ℂ,g z • F z) = ∫ z,g z • G z) : EqOn F G U := by
  let H := fun z=>F z-G z
  have hc : ContinuousOn H U := cf.sub cg
  have ae := op.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hc.locallyIntegrableOn (μ:=volume) op.measurableSet)
    (by
      intro g sm sp inc
      change (∫ z : ℂ,g z • (F z-G z))=0
      simp only [smul_sub]
      rw [integral_sub (spinTestProduct_integrable op cf sm.continuous sp inc)
        (spinTestProduct_integrable op cg sm.continuous sp inc),tests g sm sp inc,sub_self])
  have identical := Measure.eqOn_open_of_ae_eq (μ:=volume) ((ae_restrict_iff' op.measurableSet).mpr ae) op hc
    (continuousOn_const (c:=(0:ℂ)))
  exact fun z hz=>sub_eq_zero.mp (identical hz)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E) (i j : P.points) (L : spinDbarBanachSections P →L[ℂ] ℂ)

theorem originalSpinCurve_dual_density_overlap (ann : ∀ s : spinAtlasSmoothSections E,L (spinDbarOriginal E P s)=0) :
    EqOn (spinDualDensity P i L) (spinPulledDualDensity P i j L) (spinDualPlaneOverlap P i j) := by
  let c := chartAt ℂ i.val
  let d := chartAt ℂ j.val
  let t := c.symm.trans d
  have dense (a b : P.points) {z : ℂ} (hz : z∈spinDualPlaneOverlap P a b) :
      ContinuousAt (spinDualDensity P a L) z :=
    (spinDualDensity_holomorphic P a L z (P.cutoff_one a z (spinDualPlaneOverlap_subset P a b hz))).continuousAt
  apply spinDomainDensity_unique (spinDualPlaneOverlap_open P i j) (fun z hz=>(dense i j hz).continuousWithinAt)
  · intro z hz
    let y := c.symm z
    have info := spinDualPlaneOverlap_char P i j hz
    have yi := P.inside i (interior_subset info.2.1)
    have yj := P.inside j (interior_subset info.2.2)
    have member : t z∈spinDualPlaneOverlap P j i := ⟨y,⟨info.2.2,info.2.1⟩,rfl⟩
    have hol : AnalyticAt ℂ t z := (complexAtlas_realized_transition
      (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) i.val) (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) j.val)
      (show z∈t.source from ⟨info.1,yj.1⟩)).analyticAt
    exact (((hol.deriv.continuousAt.norm.pow 2).smul (((spinDbarCoefficientTransition_continuousAt E j.val i.val y yj yi).comp
      (c.continuousAt_symm info.1)).mul ((dense j i member).comp hol.continuousAt)))).continuousWithinAt
  · intro g sm sp inc
    let v := fun z=>(g z:ℂ)
    have svo : tsupport v=tsupport g := by
      unfold tsupport
      congr 1
      ext z
      simp [Function.mem_support,v]
    have eq := spinDualDensity_test_integral_eq P i j v (Complex.ofRealCLM.contDiff.comp sm)
      (by change IsCompact (tsupport v);rwa [svo]) (svo ▸ inc) L ann
    simpa [Complex.real_smul,v] using eq

/-- Cotangent-dual overlap law, with the holomorphic line transition on the
left and the holomorphic complex coordinate derivative on the right. -/
theorem originalSpinCurve_dual_holomorphic_transition (ann : ∀ s : spinAtlasSmoothSections E,L (spinDbarOriginal E P s)=0)
    (y : Y) (hy : y∈spinDualOverlap P i j) :
    spinDualDensity P i L (chartAt ℂ i.val y) * bundleSectionLocalCoefficient E (bundleUnitFrame E j.val) i.val i.val (chartAt ℂ i.val y) =
      deriv ((chartAt ℂ i.val).symm.trans (chartAt ℂ j.val)) (chartAt ℂ i.val y) * spinDualDensity P j L (chartAt ℂ j.val y) := by
  let c := chartAt ℂ i.val
  let d := chartAt ℂ j.val
  let z := c y
  let h := c.symm.trans d
  let u := deriv h z
  let a := bundleSectionLocalCoefficient E (bundleUnitFrame E j.val) i.val i.val z
  have yi := P.inside i (interior_subset hy.1)
  have yj := P.inside j (interior_subset hy.2)
  have idc := spinDbarCoefficientTransition_comp E i.val j.val i.val y yi yj yi
  rw [spinDbarCoefficientTransition_self E i.val y yi] at idc
  let b := spinDbarCoefficientTransition E j.val i.val y
  change a*conj u*b=1 at idc
  have zval := originalSpinCurve_dual_density_overlap P i j L ann (mem_image_of_mem c hy)
  change spinDualDensity P i L z = (‖u‖^2:ℝ) • (spinDbarCoefficientTransition E j.val i.val (c.symm (c y)) * spinDualDensity P j L (h (c y))) at zval
  rw [c.left_inv yi.1,show h (c y)=d y from congrArg d (c.left_inv yi.1),Complex.real_smul] at zval
  have norm : (↑(‖u‖^2:ℝ):ℂ)=u*conj u := by rw [Complex.mul_conj',←Complex.ofReal_pow]
  change spinDualDensity P i L z * a = u * spinDualDensity P j L (d y)
  rw [zval,norm]
  change u*conj u*(b*spinDualDensity P j L (d y))*a=_
  linear_combination (u*spinDualDensity P j L (d y))*idc

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dual_holomorphic_transition
