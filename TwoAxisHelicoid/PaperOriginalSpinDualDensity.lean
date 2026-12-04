import TwoAxisHelicoid.PaperSpinDualProbeKernels

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

def spinDualSurfaceProbe (i : P.points) : C(↥(spinCutOneDomain (P.cutoff i)),spinDbarBanachSections P) :=
  spinDbarPushFamily P i.val _ (P.cutoff_compact i) (P.cutoff_inside i)
    (spinDualProbeKernel (P.cutoff i) (P.cutoff_smooth i)) (spinDualProbeKernel_support _ _)

private def spinDualSurfaceDivided (i : P.points) (w₀ : spinCutOneDomain (P.cutoff i)) :
    C(↥(spinCutOneDomain (P.cutoff i)),spinDbarBanachSections P) :=
  spinDbarPushFamily P i.val _ (P.cutoff_compact i) (P.cutoff_inside i)
    (spinDualDividedKernel (P.cutoff i) (P.cutoff_smooth i) w₀) (spinDualDividedKernel_support _ _ w₀)

theorem spinDualSurfaceProbe_analytic (i : P.points) : AnalyticOnNhd ℂ (spinOnOpen (spinDualSurfaceProbe P i)) (spinCutOneDomain (P.cutoff i)) := by
  apply spinOnOpen_analytic_divided_difference (spinCutOneDomain_open _) _ (spinDualSurfaceDivided P i)
  intro w₀ w
  apply Subtype.ext
  funext j
  apply ContinuousMap.ext
  intro y
  let p := i.val
  let q := j.val
  let c := chartAt ℂ p
  let a := spinDbarCoefficientTransition E q p y.val
  let k := spinDualProbeKernel (P.cutoff i) (P.cutoff_smooth i)
  let d := spinDualDividedKernel (P.cutoff i) (P.cutoff_smooth i) w₀
  change spinDbarPushCoeff (E:=E) p q (fun u z=>k (u,z)) w y.val -
    spinDbarPushCoeff (E:=E) p q (fun u z=>k (u,z)) w₀ y.val =
    (w.val-w₀.val)*spinDbarPushCoeff (E:=E) p q (fun u z=>d (u,z)) w y.val
  by_cases hy : y.val∈spinLocalChartDomain E p
  · simp only [spinDbarPushCoeff,ite_eq_left hy]
    change a*k (w,c y.val)-a*k (w₀,c y.val)=(w.val-w₀.val)*(a*d (w,c y.val))
    rw [←mul_sub,spinDualProbeKernel_difference]
    ring
  · simp [spinDbarPushCoeff,hy]

/-- A continuous functional on global coefficients determines a genuine
holomorphic scalar density in the open core of each patch. -/
def spinDualDensity (i : P.points) (L : spinDbarBanachSections P →L[ℂ] ℂ) (z : ℂ) : ℂ :=
  -L (spinOnOpen (spinDualSurfaceProbe P i) z)


theorem spinDualDensity_holomorphic (i : P.points) (L : spinDbarBanachSections P →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (spinDualDensity P i L) (spinCutOneDomain (P.cutoff i)) :=
  fun w hw=>((L.analyticAt _).comp (spinDualSurfaceProbe_analytic P i w hw)).neg

omit [CompactSpace Y] in
theorem spinDbarRemainderKernel_eq_probe (i : P.points) (w : ↥(spinDbarPlaneSource P i)) :
    spinDbarGlobalRemainderKernel P i w =
      (P.weight i (spinDbarPlaneSourcePoint P i w):ℂ) • spinOnOpen (spinDualSurfaceProbe P i) w.val := by
  classical
  have inner : w.val∈spinCutOneDomain (P.cutoff i) := P.cutoff_one i w.val w.property
  rw [spinOnOpen_eq _ _ inner]
  apply Subtype.ext
  funext j
  apply ContinuousMap.ext
  intro y
  let a : ℂ := P.weight i (spinDbarPlaneSourcePoint P i w)
  change spinDbarPushCoeff (E:=E) i.val j.val (fun u z=>spinDbarRemainderPlaneKernel P i (u,z)) w y.val =
    a*spinDbarPushCoeff (E:=E) i.val j.val (fun u z=>spinDualProbeKernel (P.cutoff i) (P.cutoff_smooth i) (u,z)) ⟨w.val,inner⟩ y.val
  by_cases hy : y.val∈spinLocalChartDomain E i.val
  · simp only [spinDbarPushCoeff,ite_eq_left hy]
    change _ * ((Real.pi:ℂ)⁻¹*a*spinDbar (P.cutoff i) (chartAt ℂ i.val y.val) * ((chartAt ℂ i.val y.val)-w.val)⁻¹) =
      a*(_*((Real.pi:ℂ)⁻¹*spinDbar (P.cutoff i) (chartAt ℂ i.val y.val) * ((chartAt ℂ i.val y.val)-w.val)⁻¹))
    ring
  · simp [spinDbarPushCoeff,hy]

theorem originalSpinCurve_dbar_annihilator_density (L : spinDbarBanachSections P →L[ℂ] ℂ)
    (ann : ∀ s : spinAtlasSmoothSections E, L (spinDbarOriginal E P s)=0)
    (f : spinDbarBanachSections P) (sf : f∈spinDbarSmoothData P) :
    L f = ∑ i : P.points,∫ w : ↥(spinDbarPlaneSource P i),
      spinDbarWeightedSource P i f w.val * spinDualDensity P i L w.val ∂(spinDbarPlaneMeasure P i) := by
  have global := congrArg L (originalSpinCurve_dbar_global_parametrix P f sf)
  rw [ann,map_add] at global
  have neg : L f = -L (spinDbarGlobalRemainder P f) := eq_neg_of_add_eq_zero_left global.symm
  rw [neg]
  change -(L ((∑ i : P.points,spinDbarSurfaceColumn P i) f))=_
  rw [sum_apply,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let k := spinDbarGlobalRemainderKernel P i
  let g := spinDbarPlaneRestriction P i f
  let μ := spinDbarPlaneMeasure P i
  change -L (∫ w,g w • k w ∂μ)=_
  have it : Integrable (fun w=>g w • k w) μ := (g.continuous.smul k.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←ContinuousLinearMap.integral_comp_comm _ it,←integral_neg]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [map_smul,spinDbarWeightedSource_eq_input P i f w]
  change -(g w * L (spinDbarGlobalRemainderKernel P i w)) =
    ((P.weight i (spinDbarPlaneSourcePoint P i w):ℂ)*g w) * (-L (spinOnOpen (spinDualSurfaceProbe P i) w.val))
  rw [spinDbarRemainderKernel_eq_probe P i w,map_smul]
  change -(g w * ( _ * _ )) = _
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDualDensity_holomorphic
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_annihilator_density
