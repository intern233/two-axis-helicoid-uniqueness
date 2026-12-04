import TwoAxisHelicoid.PaperOriginalSpinDolbeaultRange
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

/-- The open region where a cutoff is locally the constant one. -/
def spinCutOneDomain (cut : ℂ → ℂ) : Set ℂ := {w | cut =ᶠ[𝓝 w] fun _=>1}

theorem spinCutOneDomain_open (cut : ℂ → ℂ) : IsOpen (spinCutOneDomain cut) :=
  isOpen_iff_mem_nhds.mpr (fun _ hx=>hx.eventually_nhds)

private theorem spinCutDbar_zero {cut : ℂ → ℂ} {w : ℂ} (ww : w∈spinCutOneDomain cut) :
    spinDbar cut =ᶠ[𝓝 w] 0 := by
  filter_upwards [ww.eventually_nhds] with z hz
  change cut =ᶠ[𝓝 z] (fun _=>1) at hz
  unfold spinDbar
  rw [hz.fderiv_eq]
  simp

/-- Banach-valued holomorphy from continuously extended divided differences on
an actual open plane domain, with no differentiability assumption. -/
def spinOnOpen {U : Set ℂ} {X : Type*} [Zero X] (f : U → X) (w : ℂ) : X := by
  classical
  exact if h : w∈U then f ⟨w,h⟩ else 0

theorem spinOnOpen_eq {U : Set ℂ} {X : Type*} [Zero X] (f : U → X) (w : ℂ) (hw : w∈U) :
    spinOnOpen f w=f ⟨w,hw⟩ := by simp [spinOnOpen,hw]

theorem spinOnOpen_continuousAt {U : Set ℂ} {X : Type*} [Zero X] [TopologicalSpace X]
    (op : IsOpen U) (f : C(U,X)) (w : ℂ) (hw : w∈U) : ContinuousAt (spinOnOpen f) w := by
  have hc : ContinuousOn (spinOnOpen f) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert f.continuous using 1
    ext x
    exact spinOnOpen_eq f x.val x.property
  exact (hc w hw).continuousAt (op.mem_nhds hw)

theorem spinOnOpen_analytic_divided_difference {U : Set ℂ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (op : IsOpen U) (f : C(U,X))
    (d : U → C(U,X)) (hd : ∀ w₀ w : U,f w-f w₀=(w.val-w₀.val) • d w₀ w) :
    AnalyticOnNhd ℂ (spinOnOpen f) U := by
  apply DifferentiableOn.analyticOnNhd _ op
  intro z hz
  let w₀ : U := ⟨z,hz⟩
  have deriv : HasDerivAt (spinOnOpen f) (d w₀ w₀) z := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have lim := (spinOnOpen_continuousAt op (d w₀) z hz).tendsto.mono_left (show 𝓝[≠] z ≤ 𝓝 z from nhdsWithin_le_nhds)
    rw [spinOnOpen_eq (d w₀) z hz] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ w in 𝓝 z,w∈U from op.mem_nhds hz).filter_mono nhdsWithin_le_nhds] with w ne hw
    have n : w-z≠0 := sub_ne_zero.mpr ne
    simp only [slope_def_module,spinOnOpen_eq f w hw,spinOnOpen_eq f z hz,spinOnOpen_eq (d w₀) w hw]
    change d w₀ ⟨w,hw⟩=(w-z)⁻¹ • (f ⟨w,hw⟩ - f w₀)
    rw [hd w₀ ⟨w,hw⟩,←smul_assoc]
    simp [w₀,n]
  exact deriv.differentiableAt.differentiableWithinAt

/-- Cutoff Cauchy kernels depending on an arbitrary source point in the open
constant region; the fixed parameter inserts a second factor for the divided
difference. Both kernels extend continuously across the apparent diagonals. -/
def spinDualProbeKernel (cut : ℂ → ℂ) (sm : ContDiff ℝ ∞ cut) :
    C(↥(spinCutOneDomain cut) × ℂ,ℂ) := by
  let b := spinDbar cut
  have bc : Continuous b := by
    have ev (v : ℂ) := (sm.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=v))
    exact ((ev 1).add (continuous_const.mul (ev I))).div_const _
  refine ⟨fun wz=>(Real.pi:ℂ)⁻¹*b wz.2*(wz.2-wz.1.val)⁻¹,continuous_iff_continuousAt.mpr (fun wz=>?_)⟩
  by_cases eq : wz.2=wz.1.val
  · have tend : Tendsto (fun a : ↥(spinCutOneDomain cut) × ℂ=>a.2) (𝓝 wz) (𝓝 wz.1.val) := eq ▸ continuous_snd.continuousAt.tendsto
    apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(spinCutDbar_zero wz.1.property).comp_tendsto tend] with a ha
    change b a.2=0 at ha
    simp [ha]
  · exact ((continuousAt_const.mul (bc.comp continuous_snd).continuousAt).mul
      ((continuous_snd.continuousAt.sub (continuous_subtype_val.comp continuous_fst).continuousAt).inv₀ (sub_ne_zero.mpr eq)))

def spinDualDividedKernel (cut : ℂ → ℂ) (sm : ContDiff ℝ ∞ cut) (w₀ : spinCutOneDomain cut) :
    C(↥(spinCutOneDomain cut) × ℂ,ℂ) := by
  let k := spinDualProbeKernel cut sm
  refine ⟨fun wz=>k wz*(wz.2-w₀.val)⁻¹,continuous_iff_continuousAt.mpr (fun wz=>?_)⟩
  by_cases eq : wz.2=w₀.val
  · have tend : Tendsto (fun a : ↥(spinCutOneDomain cut) × ℂ=>a.2) (𝓝 wz) (𝓝 w₀.val) := eq ▸ continuous_snd.continuousAt.tendsto
    apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(spinCutDbar_zero w₀.property).comp_tendsto tend] with a ha
    change spinDbar cut a.2=0 at ha
    change _ * spinDbar cut a.2 * _ * _=0
    simp [ha]
  · exact k.continuous.continuousAt.mul ((continuous_snd.continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr eq))

theorem spinDualProbeKernel_support (cut : ℂ → ℂ) (sm : ContDiff ℝ ∞ cut) (w : spinCutOneDomain cut) (z : ℂ) (hz : z∉tsupport cut) :
    spinDualProbeKernel cut sm (w,z)=0 := by
  have eq := (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq (𝕜:=ℝ)
  change (Real.pi:ℂ)⁻¹ * spinDbar cut z * _ = 0
  simp [spinDbar,eq]

theorem spinDualDividedKernel_support (cut : ℂ → ℂ) (sm : ContDiff ℝ ∞ cut) (w₀ w : spinCutOneDomain cut) (z : ℂ) (hz : z∉tsupport cut) :
    spinDualDividedKernel cut sm w₀ (w,z)=0 := by
  change spinDualProbeKernel cut sm (w,z)*_=0
  rw [spinDualProbeKernel_support cut sm w z hz,zero_mul]

theorem spinDualProbeKernel_difference (cut : ℂ → ℂ) (sm : ContDiff ℝ ∞ cut) (w₀ w : spinCutOneDomain cut) (z : ℂ) :
    spinDualProbeKernel cut sm (w,z) - spinDualProbeKernel cut sm (w₀,z) =
      (w.val-w₀.val)*spinDualDividedKernel cut sm w₀ (w,z) := by
  change (Real.pi:ℂ)⁻¹*spinDbar cut z*(z-w.val)⁻¹ - (Real.pi:ℂ)⁻¹*spinDbar cut z*(z-w₀.val)⁻¹ =
    _*((Real.pi:ℂ)⁻¹*spinDbar cut z*(z-w.val)⁻¹*(z-w₀.val)⁻¹)
  by_cases eq : z=w.val
  · have zero : spinDbar cut z=0 := eq ▸ (spinCutDbar_zero w.property).self_of_nhds
    simp [zero]
  by_cases eq' : z=w₀.val
  · have zero : spinDbar cut z=0 := eq' ▸ (spinCutDbar_zero w₀.property).self_of_nhds
    simp [zero]
  field_simp [sub_ne_zero.mpr eq,sub_ne_zero.mpr eq']
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinOnOpen_analytic_divided_difference
#print axioms TwoAxisHelicoid.Paper.spinDualProbeKernel_difference
