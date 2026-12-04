import TwoAxisHelicoid.PaperSpinCorrectionAwayPole
import TwoAxisHelicoid.PaperSpinLaurentMatching
import TwoAxisHelicoid.PaperSpinPoleKernelEquivalence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable {p : Y} {d : OpenPartialHomeomorph Y ℂ} {u : ∀ y,E y} (C : SpinPrincipalCutChart E p d u)
  (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n)) (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0)
  (P : SpinDbarPatchCover E)

/-- A smooth solution correcting a cutoff pole is holomorphic around the
marked point, since the cutoff is locally one there. -/
theorem spinPolarCorrection_holomorphic_at_center (s : spinAtlasSmoothSections E) (sol : spinDbarOriginal E P s=(spinPolarSource P C n ell hd hp h0).val) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,s.val y⟩ : TotalSpace ℂ E)) p := by
  let c := chartAt ℂ p
  let z₀ := c p
  let f := bundleSectionLocalCoefficient E s.val p p
  have hpc : p∈spinLocalChartDomain E p := ⟨mem_chart_source ℂ p,mem_baseSet_trivializationAt ℂ E p⟩
  have near : ∀ᶠ z in 𝓝 z₀,DifferentiableAt ℂ f z := by
    filter_upwards [spinDbarNear_chart_pair p p p hpc hpc,spinCutPolarDbar_near_center C n ell] with z inz zero
    let y := c.symm z
    have zy : c y = z := c.right_inv inz.1
    have smooth := s.property p y inz.2.1
    have actual := (spinDbarOriginal_read E P s p y inz.2.1).symm
    rw [sol,spinPolarSource_read C n ell hd hp h0 P p y inz.2.1] at actual
    unfold spinDbarPushCoeff at actual
    rw [ite_eq_left inz.2.1] at actual
    change spinDbar f (c y) = _ * spinCutPolarDbar C n ell (c y) at actual
    change spinCutPolarDbar C n ell z=0 at zero
    rw [zy,zero,mul_zero] at actual
    change ContDiffAt ℝ ∞ f (c y) at smooth
    rw [zy] at smooth
    exact (spinDbar_eq_zero_iff (smooth.differentiableAt (by simp))).1 actual
  obtain ⟨V,all,op,center⟩ := mem_nhds_iff.mp near
  have hol : DifferentiableOn ℂ f V := fun z hz=>(all hz).differentiableWithinAt
  exact spinAtlasHolomorphic_eval s.val p p hpc (hol.analyticOnNhd op z₀ center)

include hp h0 in
omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinCutPolar_marked_frame :
    ∀ᶠ z in 𝓝 (0:ℂ),spinBundlePush (E:=E) p (spinCutPolar C n ell) (d.symm z) =
      (spinPrincipalNumerator n ell z/z^n) • u (d.symm z) := by
  let c := chartAt ℂ p
  let t := c.symm.trans d
  have zt : (0:ℂ)∈d.target := h0 ▸ d.map_source hp
  have co : d.symm 0=p := h0 ▸ d.left_inv hp
  have c0 : p∈spinLocalChartDomain E p := ⟨mem_chart_source ℂ p,mem_baseSet_trivializationAt ℂ E p⟩
  have op : IsOpen (spinLocalChartDomain E p) := c.open_source.inter (trivializationAt ℂ E p).open_baseSet
  have back : Tendsto d.symm (𝓝 0) (𝓝 p) := co ▸ (d.continuousAt_symm zt).tendsto
  have moved := (c.continuousAt c0.1).tendsto.comp back
  filter_upwards [d.open_target.mem_nhds zt,back.eventually (op.mem_nhds c0),moved.eventually C.one] with z hz zy one
  let x := d.symm z
  have solid : t (c x)=z := (congrArg d (c.left_inv zy.1)).trans (d.right_inv hz)
  have frame := spinFrameUnit_rep E u p x zy
  unfold spinBundlePush
  rw [ite_eq_left (show d.symm z ∈ spinLocalChartDomain E p from zy)]
  change (C.cut (c x)*(spinPrincipalNumerator n ell (t (c x))/(t (c x))^n * bundleSectionLocalCoefficient E u p p (c x))) • bundleUnitFrame E p x=_
  rw [show C.cut (c x)=1 from one,one_mul,solid,←smul_smul,←frame]

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinLocalHolomorphicQuotient (s : ∀ x,E x) (hs : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,s x⟩ : TotalSpace ℂ E)) p)
    (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0)
    (hu : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) p) (nz : u p≠0) :
    ∃ g : ℂ → ℂ,AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),s (d.symm z)=g z • u (d.symm z) := by
  let e := trivializationAt ℂ E p
  let coord (S : ∀ y,E y) (z : ℂ) := (e ⟨d.symm z,S (d.symm z)⟩).2
  have ep : p∈e.baseSet := mem_baseSet_trivializationAt ℂ E p
  have target : (0:ℂ)∈d.target := h0 ▸ d.map_source hp
  have eq : d.symm 0=p := h0 ▸ d.left_inv hp
  have ana (S : ∀ x,E x) (h : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,S x⟩ : TotalSpace ℂ E)) p) : AnalyticAt ℂ (coord S) 0 :=
    ((eq ▸ (e.contMDiffAt_section_iff ep).1 h).comp 0 (contMDiffAt_symm_of_mem_maximalAtlas hd target)).contDiffAt.analyticAt
  have nzu : coord u 0≠0 := by
    change (e ⟨d.symm 0,u (d.symm 0)⟩).2≠0
    rw [eq]
    intro z
    exact nz ((e.linearEquivAt ℂ p ep).injective (z.trans (map_zero _).symm))
  refine ⟨fun z=>coord s z / coord u z,(ana s hs).div (ana u hu) nzu,?_⟩
  filter_upwards [(d.continuousAt_symm target).eventually (eq ▸ e.open_baseSet.mem_nhds ep),
    (ana u hu).continuousAt.eventually_ne nzu] with z hz non
  apply (e.linearEquivAt ℂ _ hz).injective
  rw [map_smul]
  change coord s z=(coord s z/coord u z)*coord u z
  exact (div_mul_cancel₀ _ non).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPolarCorrection_holomorphic_at_center
#print axioms TwoAxisHelicoid.Paper.spinCutPolar_marked_frame
