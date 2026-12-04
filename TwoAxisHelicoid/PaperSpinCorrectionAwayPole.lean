import TwoAxisHelicoid.PaperSpinCutPrincipalData

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable {p : Y} {d : OpenPartialHomeomorph Y ℂ} {u : ∀ y,E y} (C : SpinPrincipalCutChart E p d u)
  (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n)) (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0)
  (P : SpinDbarPatchCover E)

omit [T2Space Y] in
theorem spinAtlasHolomorphic_eval (s : ∀ y,E y) (p y : Y) (hy : y∈spinLocalChartDomain E p)
    (h : AnalyticAt ℂ (bundleSectionLocalCoefficient E s p p) (chartAt ℂ p y)) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,s y⟩ : TotalSpace ℂ E)) y := by
  let c := chartAt ℂ p
  let e := trivializationAt ℂ E p
  have hc := h.contDiffAt.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) hy.1)
  apply (e.contMDiffAt_section_iff hy.2).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hy.1] with x hx
  exact congrArg (fun y=>(e ⟨y,s y⟩).2) (c.left_inv hx).symm

omit [T2Space Y] in
theorem spinAtlasHolomorphic_of_CauchyRiemann (s : ∀ y,E y) (V : Set Y) (op : IsOpen V)
    (cr : ∀ p y,y∈V → y∈spinLocalChartDomain E p →
      DifferentiableAt ℂ (bundleSectionLocalCoefficient E s p p) (chartAt ℂ p y)) :
    ∀ y∈V,ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,s y⟩ : TotalSpace ℂ E)) y := by
  intro y hy
  let c := chartAt ℂ y
  let U := spinLocalChartDomain E y
  let W := c '' (V ∩ U)
  have up : IsOpen U := c.open_source.inter (trivializationAt ℂ E y).open_baseSet
  have wp : IsOpen W := c.isOpen_image_of_subset_source (op.inter up) (fun _ h=>h.2.1)
  have yi : y∈U := ⟨mem_chart_source ℂ y,mem_baseSet_trivializationAt ℂ E y⟩
  have diff : DifferentiableOn ℂ (bundleSectionLocalCoefficient E s y y) W := by
    rintro _ ⟨x,hx,rfl⟩
    exact (cr y x hx.1 hx.2).differentiableWithinAt
  exact spinAtlasHolomorphic_eval s y y yi (diff.analyticOnNhd wp (c y) ⟨y,⟨hy,yi⟩,rfl⟩)

theorem spinCutPolar_bundle_differential (q y : Y) (hq : y∈spinLocalChartDomain E q) (ne : y≠p) :
    let b := bundleSectionLocalCoefficient E (spinBundlePush p (spinCutPolar C n ell)) q q
    let z := (chartAt ℂ q) y
    ContDiffAt ℝ ∞ b z ∧ spinDbar b z = spinDbarRead P (spinPolarSource P C n ell hd hp h0).val q y := by
  intro b z
  let F := spinCutPolar C n ell
  let a := bundleSectionLocalCoefficient E (bundleUnitFrame E p) q q
  let c := chartAt ℂ p
  let k := chartAt ℂ q
  let t := k.symm.trans c
  rw [spinPolarSource_read C n ell hd hp h0 P q y hq]
  by_cases yp : y∈spinLocalChartDomain E p
  · have diff := spinCutPolar_differential_off C n ell hd hp h0 (c y)
      (fun eq=> ne (c.injOn yp.1 (mem_chart_source ℂ p) eq))
    have ana : AnalyticAt ℂ t z := (complexAtlas_realized_transition
      (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q) (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p)
      (planeChart_transition_source hq.1 yp.1)).analyticAt
    have frame := spinBundleFrameCoefficient_analytic p q y hq yp
    have tz : t z=c y := congrArg c (k.left_inv hq.1)
    have gc : ContDiffAt ℝ ∞ F (t z) := tz ▸ diff.1
    have dom := spinBundlePush_local p q y F hq yp
    refine ⟨((frame.contDiffAt.restrict_scalars ℝ).mul (gc.comp z (ana.contDiffAt.restrict_scalars ℝ))).congr_of_eventuallyEq dom,?_⟩
    have rhs := spinDbar_frame_coordinate_law (gc.differentiableAt (by simp)) ana.differentiableAt frame.differentiableAt
    rw [tz] at rhs
    change spinDbar b z = spinDbarPushCoeff (E:=E) p q (fun (_ : Unit) z=>spinCutPolarDbar C n ell z) () y
    unfold spinDbarPushCoeff
    rw [ite_eq_left yp]
    change spinDbar b z = a z*conj (deriv t z)*spinCutPolarDbar C n ell (c y)
    rw [←diff.2]
    exact (congrArg (fun T : ℂ →L[ℝ] ℂ=>(T 1+I*T I)/2) (dom.fderiv_eq (𝕜:=ℝ))).trans rhs
  · have eq := spinBundlePush_zero_near p q y (tsupport C.cut) C.compact (spinPrincipalCutChart_insideJoint C)
      F (spinCutPolar_support C n ell) hq yp
    refine ⟨contDiffAt_const.congr_of_eventuallyEq eq,?_⟩
    unfold spinDbarPushCoeff
    rw [ite_eq_right yp]
    change spinDbar (bundleSectionLocalCoefficient E (spinBundlePush p F) q q) z=0
    unfold spinDbar
    rw [eq.fderiv_eq]
    simp

theorem spinCorrectedPolar_holomorphic_off (s : spinAtlasSmoothSections E) (sol : spinDbarOriginal E P s=(spinPolarSource P C n ell hd hp h0).val)
    (y : Y) (yp : y≠p) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y=>(⟨y,(spinBundlePush (E:=E) p (spinCutPolar C n ell) - s.val) y⟩ : TotalSpace ℂ E)) y := by
  apply spinAtlasHolomorphic_of_CauchyRiemann _ {p}ᶜ isOpen_compl_singleton _ y yp
  intro q x xn xq
  let k := chartAt ℂ q
  let z := k x
  let F := spinBundlePush (E:=E) p (spinCutPolar C n ell)
  let f := bundleSectionLocalCoefficient E F q q
  let g := bundleSectionLocalCoefficient E s.val q q
  have ⟨fr,fd⟩ := spinCutPolar_bundle_differential C n ell hd hp h0 P q x xq xn
  have gr := s.property q x xq
  have same : spinDbar f z=spinDbar g z := by
    rw [←spinDbarOriginal_read E P s q x xq,sol];exact fd
  have sub : bundleSectionLocalCoefficient E (F-s.val) q q =ᶠ[𝓝 z] f-g := by
    filter_upwards [spinDbarNear_chart_pair q q x xq xq] with w hw
    exact ((trivializationAt ℂ E q).linear ℂ hw.2.1.2).map_sub _ _
  apply DifferentiableAt.congr_of_eventuallyEq _ sub
  have df := fr.differentiableAt (by simp)
  have dg := gr.differentiableAt (by simp)
  apply (spinDbar_eq_zero_iff (df.sub dg)).1
  unfold spinDbar
  rw [fderiv_sub df dg]
  change ((fderiv ℝ f z 1-fderiv ℝ g z 1)+I*(fderiv ℝ f z I-fderiv ℝ g z I))/2=0
  unfold spinDbar at same
  linear_combination same

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCorrectedPolar_holomorphic_off
