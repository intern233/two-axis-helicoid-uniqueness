import TwoAxisHelicoid.PaperSpinBundlePatchPush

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

/-- Read one coefficient as a bounded functional on the global Banach space. -/
def spinDbarReadCLM (q y : Y) : spinDbarBanachSections P →L[ℂ] ℂ := by
  let i := (spinDbarPatchInteriors_cover P y).choose
  let x : SpinDbarPatch P i := ⟨y,interior_subset (spinDbarPatchInteriors_cover P y).choose_spec⟩
  exact spinDbarCoefficientTransition E q i.val y • (ContinuousMap.evalCLM ℂ x).comp
    ((ContinuousLinearMap.proj i).comp (spinDbarBanachSections P).subtypeL)

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [T2Space Y] [CompactSpace Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarReadCLM_apply (f : spinDbarBanachSections P) (q y : Y) :
    spinDbarReadCLM P q y f = spinDbarRead P f q y := rfl

omit [CompactSpace Y] in
theorem spinDbarRead_push (p q y : Y) (hy : y∈spinLocalChartDomain E q) {W : Type*} [TopologicalSpace W]
    (S : Set ℂ) (Sc : IsCompact S) (Sv : S⊆(chartAt ℂ p) '' spinLocalChartDomain E p)
    (h : C(W × ℂ,ℂ)) (hs : ∀ w z,z∉S → h (w,z)=0) (w : W) :
    spinDbarRead P (spinDbarPushFamily P p S Sc Sv h hs w) q y =
      spinDbarPushCoeff (E:=E) p q (fun w z=>h (w,z)) w y := by
  classical
  obtain ⟨j,hj⟩ := spinDbarPatchInteriors_cover P y
  have yj := interior_subset hj
  rw [spinDbarRead_eq P _ q y hy j yj,spinDbarPushFamily_apply]
  unfold spinDbarPushCoeff
  split_ifs with inside
  · rw [←mul_assoc,spinDbarCoefficientTransition_comp E q j.val p y hy (P.inside j yj) inside]
  · rw [mul_zero]

def spinDbarColumnInput (i : P.points) (f : spinDbarBanachSections P) : C(↥(spinDbarPlaneSource P i),ℂ) :=
  ⟨fun w=>(P.weight i (spinDbarPlaneSourcePoint P i w):ℂ) * spinDbarPlaneRestriction P i f w,
    (Complex.continuous_ofReal.comp ((P.smooth i).continuous.comp
      (continuous_subtype_val.comp (spinDbarPlaneSourcePoint P i).continuous))).mul (spinDbarPlaneRestriction P i f).continuous⟩

def spinDbarColumnPlaneError (i : P.points) (f : spinDbarBanachSections P) (z : ℂ) : ℂ :=
  spinDbar (P.cutoff i) z * ((Real.pi:ℂ)⁻¹ * ∫ w : ↥(spinDbarPlaneSource P i),(z-w.val)⁻¹*spinDbarColumnInput P i f w ∂(spinDbarPlaneMeasure P i))

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [T2Space Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarColumnPlaneError_smooth (i : P.points) (f : spinDbarBanachSections P) :
    ContDiff ℝ ∞ (spinDbarColumnPlaneError P i f) :=
  spinCutoffCauchyError_smooth _ _ (spinDbarColumnInput P i f) (P.cutoff i) (P.cutoff_smooth i) (P.cutoff_one i)

omit [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [T2Space Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarColumnPlaneError_support (i : P.points) (f : spinDbarBanachSections P) :
    Function.support (spinDbarColumnPlaneError P i f) ⊆ tsupport (P.cutoff i) := by
  intro z h
  by_contra out
  have eq := (notMem_tsupport_iff_eventuallyEq.mp out).fderiv_eq (𝕜:=ℝ)
  apply h
  unfold spinDbarColumnPlaneError spinDbar
  simp [eq]

def spinDbarSurfaceColumn (i : P.points) : spinDbarBanachSections P →L[ℂ] spinDbarBanachSections P :=
  (spinCompactKernelOperator (spinDbarPlaneMeasure P i) (spinDbarGlobalRemainderKernel P i)).comp (spinDbarPlaneRestriction P i)

/-- Every continuous source coefficient produces the actual scalar
cutoff error, extended by its original differential transition, on every patch. -/
theorem spinDbarSurfaceColumn_read (i : P.points) (f : spinDbarBanachSections P) (q y : Y) (hy : y∈spinLocalChartDomain E q) :
    spinDbarRead P (spinDbarSurfaceColumn P i f) q y =
      spinDbarPushCoeff (E:=E) i.val q (fun (_ : Unit) z=>spinDbarColumnPlaneError P i f z) () y := by
  classical
  let K := ↥(spinDbarPlaneSource P i)
  let μ := spinDbarPlaneMeasure P i
  let k := spinDbarGlobalRemainderKernel P i
  let g := spinDbarPlaneRestriction P i f
  let L := spinDbarReadCLM P q y
  have inte : Integrable (fun w : K=>g w • k w) μ := (g.continuous.smul k.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change L (∫ w : K,g w • k w ∂μ)=_
  rw [← ContinuousLinearMap.integral_comp_comm _ inte]
  have eq (w : K) : L (g w • k w) = g w * spinDbarPushCoeff (E:=E) i.val q
      (fun w z=>spinDbarRemainderPlaneKernel P i (w,z)) w y := by
    rw [map_smul]
    change g w * spinDbarRead P (spinDbarGlobalRemainderKernel P i w) q y=_
    unfold spinDbarGlobalRemainderKernel
    apply congrArg (fun x : ℂ=>g w*x)
    exact spinDbarRead_push P i.val q y hy _ (P.cutoff_compact i) (P.cutoff_inside i) (spinDbarRemainderPlaneKernel P i) _ w
  rw [funext eq]
  by_cases yi : y∈spinLocalChartDomain E i.val
  · simp only [spinDbarPushCoeff,ite_eq_left yi]
    unfold spinDbarColumnPlaneError
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with w
    change g w* (spinDbarCoefficientTransition E q i.val y * ((Real.pi:ℂ)⁻¹*
      (P.weight i (spinDbarPlaneSourcePoint P i w):ℂ)*spinDbar (P.cutoff i) (chartAt ℂ i.val y)*
      ((chartAt ℂ i.val y)-w.val)⁻¹))=_
    change _ = spinDbarCoefficientTransition E q i.val y * (spinDbar (P.cutoff i) (chartAt ℂ i.val y) *
      ((Real.pi:ℂ)⁻¹ * (((chartAt ℂ i.val y)-w.val)⁻¹ * ((P.weight i (spinDbarPlaneSourcePoint P i w):ℂ)*g w))))
    ring
  · simp [spinDbarPushCoeff,yi]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarColumnPlaneError_smooth
#print axioms TwoAxisHelicoid.Paper.spinDbarSurfaceColumn_read
