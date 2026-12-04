import TwoAxisHelicoid.PaperWeightedSpinDbarSources

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [∀ b,AddCommGroup (E b)]
  [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarNear_chart_pair (q p y : Y) (hq : y∈spinLocalChartDomain E q) (hp : y∈spinLocalChartDomain E p) :
    ∀ᶠ z in 𝓝 ((chartAt ℂ q) y),z∈(chartAt ℂ q).target ∧ (chartAt ℂ q).symm z∈spinLocalChartDomain E p ∧
      (chartAt ℂ q).symm z∈spinLocalChartDomain E q := by
  let d := chartAt ℂ q
  have op (i : Y) : IsOpen (spinLocalChartDomain E i) :=
    (chartAt ℂ i).open_source.inter (trivializationAt ℂ E i).open_baseSet
  have ht := d.map_source hq.1
  have c := d.continuousAt_symm ht
  have hy : d.symm (d y)∈spinLocalChartDomain E p ∩ spinLocalChartDomain E q := by rw [d.left_inv hq.1];exact ⟨hp,hq⟩
  exact (show ∀ᶠ z in 𝓝 (d y),z∈d.target from d.open_target.mem_nhds ht).and (c.eventually ((op p|>.inter (op q)).mem_nhds hy))

omit [T2Space Y] in
theorem spinBundleFrameCoefficient_analytic (p q y : Y) (hq : y∈spinLocalChartDomain E q) (hp : y∈spinLocalChartDomain E p) :
    AnalyticAt ℂ (bundleSectionLocalCoefficient E (bundleUnitFrame E p) q q) ((chartAt ℂ q) y) := by
  let d := chartAt ℂ q
  let e := trivializationAt ℂ E q
  have inv := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q) (d.map_source hq.1)
  have c := (e.contMDiffAt_section_iff hq.2).1 (bundleUnitFrame_holomorphic E p y hp.2)
  exact (((d.left_inv hq.1 ▸ c).comp _ inv).contDiffAt).analyticAt

def spinBundlePush (p : Y) (u : ℂ → ℂ) (y : Y) : E y := by
  classical
  exact if y∈spinLocalChartDomain E p then u (chartAt ℂ p y) • bundleUnitFrame E p y else 0

omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinBundlePush_local (p q y : Y) (u : ℂ → ℂ)
    (hq : y∈spinLocalChartDomain E q) (hp : y∈spinLocalChartDomain E p) :
    bundleSectionLocalCoefficient E (spinBundlePush p u) q q =ᶠ[𝓝 ((chartAt ℂ q) y)] fun z=>
      bundleSectionLocalCoefficient E (bundleUnitFrame E p) q q z * u (((chartAt ℂ q).symm.trans (chartAt ℂ p)) z) := by
  filter_upwards [spinDbarNear_chart_pair q p y hq hp] with z hz
  unfold spinBundlePush bundleSectionLocalCoefficient
  dsimp only
  rw [ite_eq_left hz.2.1,((trivializationAt ℂ E q).linear ℂ hz.2.2.2).map_smul]
  exact mul_comm _ _

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinBundlePush_zero_near (p q y : Y) (S : Set ℂ) (Sc : IsCompact S)
    (Sv : S ⊆ (chartAt ℂ p) '' spinLocalChartDomain E p)
    (u : ℂ → ℂ) (supp : Function.support u⊆S)
    (hq : y∈spinLocalChartDomain E q) (hp : y∉spinLocalChartDomain E p) :
    bundleSectionLocalCoefficient E (spinBundlePush p u) q q =ᶠ[𝓝 ((chartAt ℂ q) y)] 0 := by
  classical
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  let K := c.symm '' S
  have t : S⊆c.target := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := Sv hz
    exact c.map_source hx.1
  have Kc : IsCompact K := Sc.image_of_continuousOn (c.continuousOn_symm.mono t)
  have subset : K⊆spinLocalChartDomain E p := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Sv hz
    rwa [c.left_inv hx.1]
  have out : d.symm (d y) ∉ K := by rw [d.left_inv hq.1]; exact fun h=>hp (subset h)
  have inv := d.continuousAt_symm (d.map_source hq.1)
  filter_upwards [inv.eventually (Kc.isClosed.isOpen_compl.mem_nhds out),spinDbarNear_chart_pair q q y hq hq] with z hz hqz
  have zero : spinBundlePush (E:=E) p u (d.symm z)=0 := by
    unfold spinBundlePush
    split_ifs with inz
    · have no : c (d.symm z) ∉S := fun ins=>hz ⟨_,ins,c.left_inv inz.1⟩
      rw [Function.notMem_support.mp (fun h=>no (supp h)),zero_smul]
    · rfl
  exact (congrArg ((trivializationAt ℂ E q).linearEquivAt ℂ (d.symm z) hqz.2.2.2) zero).trans (map_zero _)

variable (p : Y) (S : Set ℂ) (Sc : IsCompact S) (Sv : S ⊆ (chartAt ℂ p) '' spinLocalChartDomain E p)
  (u : ℂ → ℂ) (sm : ContDiff ℝ ∞ u) (supp : Function.support u ⊆ S)

def spinBundlePushSmooth : spinAtlasSmoothSections E := by
  refine ⟨spinBundlePush p u,?_⟩
  intro q y hq
  by_cases hp : y∈spinLocalChartDomain E p
  · have tr := (complexAtlas_realized_transition
      (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q) (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p)
      (planeChart_transition_source hq.1 hp.1)).analyticAt
    have frame := spinBundleFrameCoefficient_analytic p q y hq hp
    exact ((frame.contDiffAt.restrict_scalars ℝ).mul (sm.contDiffAt.comp _ (tr.contDiffAt.restrict_scalars ℝ))).congr_of_eventuallyEq
      (spinBundlePush_local p q y u hq hp)
  · exact contDiffAt_const.congr_of_eventuallyEq (spinBundlePush_zero_near p q y S Sc Sv u supp hq hp)

theorem spinBundlePushSmooth_dbar (P : SpinDbarPatchCover E) (q y : Y) (hq : y∈spinLocalChartDomain E q) :
    spinDbarRead P (spinDbarOriginal E P (spinBundlePushSmooth p S Sc Sv u sm supp)) q y =
      spinDbarPushCoeff (E:=E) p q (fun (_ : Unit) z=>spinDbar u z) () y := by
  classical
  rw [spinDbarOriginal_read E P _ q y hq]
  by_cases hp : y∈spinLocalChartDomain E p
  · have hol := (complexAtlas_realized_transition
      (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q) (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p)
      (planeChart_transition_source hq.1 hp.1)).analyticAt.differentiableAt
    have frame := (spinBundleFrameCoefficient_analytic p q y hq hp).differentiableAt
    have eq := (spinBundlePush_local p q y u hq hp).fderiv_eq (𝕜:=ℝ)
    have law := spinDbar_frame_coordinate_law (sm.differentiable (by simp) _) hol frame
    have zy : (((chartAt ℂ q).symm.trans (chartAt ℂ p)) ((chartAt ℂ q) y))=(chartAt ℂ p) y :=
      congrArg (chartAt ℂ p) ((chartAt ℂ q).left_inv hq.1)
    rw [zy] at law
    unfold spinDbarPushCoeff
    rw [ite_eq_left hp]
    exact (congrArg (fun T : ℂ →L[ℝ] ℂ=>(T 1+I*T I)/2) eq).trans law
  · have eq := (spinBundlePush_zero_near p q y S Sc Sv u supp hq hp).fderiv_eq (𝕜:=ℝ)
    change spinDbar (bundleSectionLocalCoefficient E (spinBundlePush p u) q q) ((chartAt ℂ q) y)=_
    unfold spinDbar spinDbarPushCoeff
    rw [eq,ite_eq_right hp]
    simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBundlePushSmooth
#print axioms TwoAxisHelicoid.Paper.spinBundlePushSmooth_dbar
