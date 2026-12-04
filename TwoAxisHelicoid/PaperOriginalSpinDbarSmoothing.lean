import TwoAxisHelicoid.PaperSpinDbarColumnEvaluation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

omit [CompactSpace Y] in
theorem spinDbarPushedCoeff_smoothAt (p q y : Y) (hq : y∈spinLocalChartDomain E q)
    (S : Set ℂ) (Sc : IsCompact S) (Sv : S⊆(chartAt ℂ p) '' spinLocalChartDomain E p)
    (a : ℂ → ℂ) (sm : ContDiff ℝ ∞ a) (sp : Function.support a⊆S) :
    ContDiffAt ℝ ∞ (fun z=>spinDbarPushCoeff (E:=E) p q (fun (_ : Unit) w=>a w) () ((chartAt ℂ q).symm z)) ((chartAt ℂ q) y) := by
  classical
  let d := chartAt ℂ q
  let c := chartAt ℂ p
  by_cases hp : y∈spinLocalChartDomain E p
  · have tr := (complexAtlas_realized_transition
      (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q) (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p)
      (planeChart_transition_source hq.1 hp.1)).analyticAt
    apply ((spinDbarCoefficientTransition_smoothAt E q p y hq hp).mul
      (sm.contDiffAt.comp _ (tr.contDiffAt.restrict_scalars ℝ))).congr_of_eventuallyEq
    filter_upwards [spinDbarNear_chart_pair q p y hq hp] with z hz
    exact ite_eq_left hz.2.1
  · let K := c.symm '' S
    have t : S⊆c.target := by
      rintro z hz
      obtain ⟨x,hx,rfl⟩ := Sv hz
      exact c.map_source hx.1
    have Kc : IsCompact K := Sc.image_of_continuousOn (c.continuousOn_symm.mono t)
    have subset : K⊆spinLocalChartDomain E p := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := Sv hz
      rwa [c.left_inv hx.1]
    have out : d.symm (d y)∉K := by rw [d.left_inv hq.1];exact fun h=>hp (subset h)
    have inv := d.continuousAt_symm (d.map_source hq.1)
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [inv.eventually (Kc.isClosed.isOpen_compl.mem_nhds out)] with z hz
    unfold spinDbarPushCoeff
    split_ifs with inz
    · have no : c (d.symm z)∉S := fun ins=>hz ⟨_,ins,c.left_inv inz.1⟩
      exact mul_eq_zero_of_right _ (Function.notMem_support.mp (fun h=>no (sp h)))
    · rfl

theorem spinDbarSurfaceColumn_smoothing (i : P.points) (f : spinDbarBanachSections P) :
    spinDbarSurfaceColumn P i f ∈ spinDbarSmoothData P := by
  intro q y hq
  apply (spinDbarPushedCoeff_smoothAt i.val q y hq _ (P.cutoff_compact i) (P.cutoff_inside i)
    _ (spinDbarColumnPlaneError_smooth P i f) (spinDbarColumnPlaneError_support P i f)).congr_of_eventuallyEq
  filter_upwards [spinDbarNear_chart_pair q q y hq hq] with z hz
  exact spinDbarSurfaceColumn_read P i f q _ hz.2.2

theorem originalSpinCurve_dbar_remainder_smoothing (f : spinDbarBanachSections P) :
    spinDbarGlobalRemainder P f ∈ spinDbarSmoothData P := by
  change (∑ i : P.points,spinDbarSurfaceColumn P i) f∈_
  rw [sum_apply]
  exact Submodule.sum_mem _ (fun i _=>spinDbarSurfaceColumn_smoothing P i f)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_remainder_smoothing
