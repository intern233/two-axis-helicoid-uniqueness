import TwoAxisHelicoid.PaperOriginalSpinDualDensity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff Convolution

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

def spinLocalizedDbarForm (i : P.points) (v : ℂ → ℂ) (c : Continuous v) (supp : Function.support v⊆spinDbarPlaneSource P i) :
    spinDbarBanachSections P :=
  spinDbarPushFamily P i.val (spinDbarPlaneSource P i) (isCompact_iff_compactSpace.mpr inferInstance)
    (image_mono (P.inside i)) (⟨fun a : Unit × ℂ=>v a.2,c.comp continuous_snd⟩ : C(Unit × ℂ,ℂ))
    (fun _ _ out=>Function.notMem_support.mp (fun h=>out (supp h))) ()

theorem spinLocalizedDbarForm_read (i : P.points) (v : ℂ → ℂ) (c : Continuous v) (supp : Function.support v⊆spinDbarPlaneSource P i)
    (q y : Y) (hq : y∈spinLocalChartDomain E q) :
    spinDbarRead P (spinLocalizedDbarForm P i v c supp) q y = spinDbarPushCoeff (E:=E) i.val q (fun (_ : Unit) z=>v z) () y := by
  unfold spinLocalizedDbarForm
  exact spinDbarRead_push P i.val q y hq _ _ _ _ _ ()

def spinRestrictedDualProbe (i : P.points) : C(↥(spinDbarPlaneSource P i),spinDbarBanachSections P) :=
  (spinDualSurfaceProbe P i).comp ⟨fun w=>⟨w.val,P.cutoff_one i w.val w.property⟩,continuous_subtype_val.subtype_mk _⟩

variable (i : P.points) (v : ℂ → ℂ) (sm : ContDiff ℝ ∞ v) (supp : Function.support v⊆spinDbarPlaneSource P i)

include supp in
omit [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
private theorem spinCanonicalCauchyIntegral (z : ℂ) :
    spinCauchyTransform v z = (Real.pi:ℂ)⁻¹ *
      ∫ w : ↥(spinDbarPlaneSource P i),(z-w.val)⁻¹*v w.val ∂(spinDbarPlaneMeasure P i) := by
  let K := spinDbarPlaneSource P i
  have Kc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  unfold spinCauchyTransform
  rw [convolution_eq_swap]
  congr 1
  change (∫ w : ℂ,(z-w)⁻¹*v w)=(∫ w : K,(z-w.val)⁻¹*v w.val ∂(volume.comap ((↑) : K → ℂ)))
  rw [integral_subtype_comap Kc.measurableSet (fun w=>(z-w)⁻¹*v w)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact mul_eq_zero_of_right _ (Function.notMem_support.mp (fun h=>hx (supp h)))

/-- On one coordinate core, the annihilating functional is integration against
its single holomorphic density, for every smooth test coefficient, with no
partition weight in the integral. -/
theorem originalSpinCurve_local_annihilator_pairing (L : spinDbarBanachSections P →L[ℂ] ℂ)
    (ann : ∀ s : spinAtlasSmoothSections E,L (spinDbarOriginal E P s)=0) :
    L (spinLocalizedDbarForm P i v sm.continuous supp) =
      ∫ w : ℂ,v w * spinDualDensity P i L w := by
  classical
  let K := spinDbarPlaneSource P i
  let μ := spinDbarPlaneMeasure P i
  let k := spinRestrictedDualProbe P i
  let g : C(↥K,ℂ) := ⟨fun w=>v w.val,sm.continuous.comp continuous_subtype_val⟩
  let err := spinCompactKernelOperator μ k g
  let V := spinLocalizedDbarForm P i v sm.continuous supp
  let a := P.cutoff i
  let u := fun z=>a z*spinCauchyTransform v z
  have cc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have vc := HasCompactSupport.of_support_subset_isCompact cc supp
  have us : ContDiff ℝ ∞ u := (P.cutoff_smooth i).mul (spinCauchyTransform_contDiff v sm vc)
  have uk : Function.support u ⊆ tsupport a := by intro z hz;apply subset_closure;exact fun no=>hz (by simp [u,no])
  let s := spinBundlePushSmooth (E:=E) i.val (tsupport a) (P.cutoff_compact i) (P.cutoff_inside i) u us uk
  have it : Integrable (fun w=>g w • k w) μ := (g.continuous.smul k.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have calcD (z : ℂ) : spinDbar u z = v z + spinDbar a z * spinCauchyTransform v z := by
    have diff := (spinCauchyTransform_contDiff v sm vc).differentiable (by simp) z
    have fixed : a z*v z=v z := by
      by_cases no : v z=0
      · simp [no]
      · change P.cutoff i z*v z=v z
        rw [(P.cutoff_one i z (supp no)).self_of_nhds,one_mul]
    rw [show spinDbar u z=_ from spinDbar_product ((P.cutoff_smooth i).differentiable (by simp) z) diff,
      spinCauchyTransform_right_inverse v (sm.of_le (by simp)) vc,fixed,mul_comm]
  have equality : spinDbarOriginal E P s = V+err := by
    apply Subtype.ext
    funext j
    apply ContinuousMap.ext
    intro y
    let R := spinDbarReadCLM P j.val y.val
    have hy := P.inside j y.property
    have ev (t : spinDbarBanachSections P) : R t=t.val j y := by
      rw [show R t=spinDbarRead P t j.val y.val by rfl,spinDbarRead_eq P t j.val y.val hy j y.property,
        spinDbarCoefficientTransition_self E j.val y.val hy,one_mul]
    rw [←ev,←ev,map_add]
    change spinDbarRead P (spinDbarOriginal E P s) j.val y.val = spinDbarRead P V j.val y.val + R (∫ w,g w • k w ∂μ)
    rw [spinLocalizedDbarForm_read P i v sm.continuous supp j.val y.val hy,←ContinuousLinearMap.integral_comp_comm _ it]
    have du := spinBundlePushSmooth_dbar (E:=E) i.val (tsupport a) (P.cutoff_compact i) (P.cutoff_inside i) u us uk P j.val y.val hy
    change spinDbarRead P (spinDbarOriginal E P s) _ _ = _ at du
    rw [du]
    let c := chartAt ℂ i.val
    by_cases hp : y.val∈spinLocalChartDomain E i.val
    · simp only [spinDbarPushCoeff,ite_eq_left hp,calcD,mul_add]
      congr 1
      rw [spinCanonicalCauchyIntegral P i v supp,←mul_assoc,←mul_assoc,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with w
      rw [map_smul,ev]
      change _ = g w * spinDbarPushCoeff (E:=E) i.val j.val
        (fun w z=>spinDualProbeKernel a (P.cutoff_smooth i) (w,z)) ⟨w.val,P.cutoff_one i _ w.property⟩ y.val
      simp only [spinDbarPushCoeff,ite_eq_left hp]
      change _ = v w.val*(_*((Real.pi:ℂ)⁻¹*spinDbar a (c y.val)*(c y.val-w.val)⁻¹))
      ring
    · simp only [spinDbarPushCoeff,ite_eq_right hp,zero_add]
      symm
      apply integral_eq_zero_of_ae
      filter_upwards [] with w
      rw [map_smul,ev]
      change g w * spinDbarPushCoeff (E:=E) i.val j.val
        (fun w z=>spinDualProbeKernel a (P.cutoff_smooth i) (w,z)) ⟨w.val,P.cutoff_one i _ w.property⟩ y.val=0
      simp [spinDbarPushCoeff,hp]
  have lv := congrArg L equality
  rw [ann,map_add] at lv
  rw [show L V = -L err from eq_neg_of_add_eq_zero_left lv.symm]
  change -L (∫ w,g w • k w ∂μ)=_
  rw [←ContinuousLinearMap.integral_comp_comm _ it,←integral_neg]
  have form : (fun w : K=> -(L (g w • k w))) = (fun w : K=>v w.val*spinDualDensity P i L w.val) := by
    funext w
    rw [map_smul]
    change -(v w.val * L (spinDualSurfaceProbe P i ⟨w.val,P.cutoff_one i _ w.property⟩))=v w.val*(-L (spinOnOpen (spinDualSurfaceProbe P i) w.val))
    rw [spinOnOpen_eq _ _ (P.cutoff_one i _ w.property),mul_neg]
  rw [form]
  change (∫ w : K,v w.val*spinDualDensity P i L w.val ∂(volume.comap ((↑) : K → ℂ)))=_
  rw [integral_subtype_comap cc.measurableSet (fun w=>v w*spinDualDensity P i L w)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [Function.notMem_support.mp (fun h=>hx (supp h)),zero_mul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_local_annihilator_pairing
