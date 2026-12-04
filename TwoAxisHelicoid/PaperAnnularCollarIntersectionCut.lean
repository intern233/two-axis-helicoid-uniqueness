import TwoAxisHelicoid.PlaneOrientationCircleDegree
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic

/-! Collapsing the outside of an actual compact annular collar yields a
continuous circle-valued map whose zero fiber is exactly the central curve. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

structure SpinAnnularCollar (u : C(OrientationCircle,Y)) where
  chart : OpenPartialHomeomorph (OrientationCircle × ℝ) Y
  source : univ ×ˢ Icc (-1:ℝ) 1 ⊆ chart.source
  center : ∀ t,chart (t,0)=u t

def spinCollarCutCoordinate (s : ℝ) : OrientationCircle :=
  ((max (-1:ℝ) (min 1 s)/2:ℝ):OrientationCircle)

theorem spinCollarCutCoordinate_continuous : Continuous spinCollarCutCoordinate := by
  unfold spinCollarCutCoordinate
  fun_prop

theorem spinCollarCutCoordinate_eq_base {s : ℝ} (outside : s∉Ioo (-1:ℝ) 1) :
    spinCollarCutCoordinate s=((1/2:ℝ):OrientationCircle) := by
  by_cases le : s≤ -1
  · have eq : (-(1/2:ℝ):OrientationCircle)=((1/2:ℝ):OrientationCircle) := by
      calc
        (-(1/2:ℝ):OrientationCircle) = (((-(1/2:ℝ))+1:ℝ):OrientationCircle) := (AddCircle.coe_add_period ..).symm
        _ = _ := by norm_num
    simpa [spinCollarCutCoordinate,min_eq_right (show s≤1 by linarith),max_eq_left le,neg_div] using eq
  · have ge : 1≤s := le_of_not_gt (fun hs=>outside ⟨lt_of_not_ge le,hs⟩)
    simp [spinCollarCutCoordinate,min_eq_left ge]

theorem spinCollarCutCoordinate_eq_zero {s : ℝ} : spinCollarCutCoordinate s=0 ↔ s=0 := by
  have low : -1≤max (-1:ℝ) (min 1 s) := le_max_left .. 
  have high : max (-1:ℝ) (min 1 s)≤1 := max_le (by norm_num) (min_le_left ..)
  constructor
  · intro h
    obtain ⟨k,eq⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h
    change k • (1:ℝ)=max (-1:ℝ) (min 1 s)/2 at eq
    simp only [zsmul_eq_mul,mul_one] at eq
    have lk : (-1:ℤ)<k := by exact_mod_cast (show (-1:ℝ)<k by linarith)
    have hk : k<(1:ℤ) := by exact_mod_cast (show (k:ℝ)<1 by linarith)
    have ez : k=0 := by omega
    rw [ez,Int.cast_zero] at eq
    rcases le_total s 1 with l|r
    · rw [min_eq_right l] at eq
      rcases le_total (-1:ℝ) s with ls|sl
      · rw [max_eq_right ls] at eq;linarith
      · rw [max_eq_left sl] at eq;linarith
    · rw [min_eq_left r,max_eq_right (by norm_num)] at eq;linarith
  · rintro rfl
    norm_num [spinCollarCutCoordinate]

theorem spinCollarCut_base_ne_zero : ((1/2:ℝ):OrientationCircle)≠0 := by
  have h := @spinCollarCutCoordinate_eq_zero 1
  simpa [spinCollarCutCoordinate] using (fun e=>one_ne_zero (h.mp e))

omit [T2Space Y] in
def SpinAnnularCollar.cutFun {u : C(OrientationCircle,Y)} (C : SpinAnnularCollar u) (y : Y) : OrientationCircle := by
  classical
  exact if y∈C.chart.target then spinCollarCutCoordinate (C.chart.symm y).2 else ((1/2:ℝ):OrientationCircle)

theorem SpinAnnularCollar.cutFun_continuous {u : C(OrientationCircle,Y)} (C : SpinAnnularCollar u) : Continuous C.cutFun := by
  let A : Set (OrientationCircle×ℝ) := univ ×ˢ Icc (-1:ℝ) 1
  have K : IsCompact (C.chart '' A) := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (C.chart.continuousOn.mono C.source)
  rw [continuous_iff_continuousAt]
  intro y
  by_cases yt : y∈C.chart.target
  · have loc : C.cutFun =ᶠ[𝓝 y] fun z=>spinCollarCutCoordinate (C.chart.symm z).2 := by
      filter_upwards [C.chart.open_target.mem_nhds yt] with z hz
      simp [cutFun,hz]
    exact (spinCollarCutCoordinate_continuous.continuousAt.comp
      (continuous_snd.continuousAt.comp (C.chart.symm.continuousAt yt))).congr_of_eventuallyEq loc
  · have yn : y∉C.chart '' A := by rintro ⟨x,hx,rfl⟩;exact yt (C.chart.map_source (C.source hx))
    have loc : C.cutFun =ᶠ[𝓝 y] fun _=>((1/2:ℝ):OrientationCircle) := by
      filter_upwards [K.isClosed.isOpen_compl.mem_nhds yn] with z hz
      by_cases h : z∈C.chart.target
      · rw [cutFun,ite_eq_left h]
        apply spinCollarCutCoordinate_eq_base
        intro m
        exact hz ⟨C.chart.symm z,⟨mem_univ _,⟨m.1.le,m.2.le⟩⟩,C.chart.right_inv h⟩
      · simp [cutFun,h]
    exact continuousAt_const.congr_of_eventuallyEq loc

def SpinAnnularCollar.cut {u : C(OrientationCircle,Y)} (C : SpinAnnularCollar u) : C(Y,OrientationCircle) := ⟨C.cutFun,C.cutFun_continuous⟩

theorem SpinAnnularCollar.cut_zero_fiber {u : C(OrientationCircle,Y)} (C : SpinAnnularCollar u) :
    C.cut ⁻¹' {0}=range u := by
  ext y
  change C.cutFun y=0 ↔ _
  constructor
  · intro z
    by_cases yt : y∈C.chart.target
    · have e : (C.chart.symm y).2=0 := spinCollarCutCoordinate_eq_zero.mp (by simpa [cutFun,yt] using z)
      refine ⟨(C.chart.symm y).1,?_⟩
      rw [←C.center,←e,Prod.mk.eta,C.chart.right_inv yt]
    · exact (spinCollarCut_base_ne_zero (by simpa [cutFun,yt] using z)).elim
  · rintro ⟨t,rfl⟩
    have m : (t,(0:ℝ))∈C.chart.source := C.source ⟨mem_univ _,by norm_num⟩
    rw [←C.center,cutFun,ite_eq_left (C.chart.map_source m),C.chart.left_inv m]
    exact spinCollarCutCoordinate_eq_zero.mpr rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinAnnularCollar.cut_zero_fiber
