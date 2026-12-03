import TwoAxisHelicoid.PaperFCSWeightedDisk
import TwoAxisHelicoid.AnalyticCompositionLaplacian
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology InnerProductSpace Laplacian Metric
open scoped Topology ContDiff NNReal

/-- Fischer-Colbrie--Schoen's disk obstruction for an actual conformal
length density. The distance from one center needs only its proper closed
balls and the elementary straight-segment upper bound for length. -/
theorem fcs_unstable_complete_conformal_disk {h D : ℂ→ℝ}
    (regular : ∀ z∈ball (0:ℂ) 1,AnalyticAt ℝ h z ∧ 0<h z)
    (proper : ∀ T : ℝ, IsCompact {z : ℂ | z∈ball (0:ℂ) 1 ∧ D z≤T})
    (length : ∀ x∈ball (0:ℂ) 1, ∀ y∈ball (0:ℂ) 1, ∀ L : ℝ,
      (∀ z∈segment ℝ x y, (h z)⁻¹≤L) → dist (D x) (D y)≤L*dist x y) :
    ∃ f : ℂ→ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f⊆ball (0:ℂ) 1 ∧
      (∫ z, planeGradientSq f z+(Δ (fun w=>Real.log (h w))) z*(f z)^2)<0 := by
  classical
  let U := ball (0:ℂ) 1
  have ou : IsOpen U := isOpen_ball
  have cv : Convex ℝ U := convex_ball _ _
  have origin : (0:ℂ)∈U := mem_ball_self zero_lt_one
  have finite : volume U≠⊤ := measure_ball_lt_top.ne
  have slope (z : ℂ) (u : z∈U) : ∃ O∈𝓝 z, ∀ x∈O, ∀ y∈O, dist (D x) (D y)≤(2/h z)*dist x y := by
    have hp := (regular z u).2
    have halfBound : ∀ᶠ w in 𝓝 z, h z/2<h w :=
      (regular z u).1.continuousAt.tendsto (Ioi_mem_nhds (half_lt_self hp))
    have hN : ∀ᶠ w in 𝓝 z, w∈U ∧ h z/2<h w :=
      (show ∀ᶠ w in 𝓝 z, w∈U from ou.mem_nhds u).and halfBound
    obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨ball z δ,ball_mem_nhds z dp,?_⟩
    intro x hx y hy
    apply length x (near hx).1 y (near hy).1
    intro w hw
    have small := near ((convex_ball z δ).segment_subset hx hy hw)
    have pos := (half_pos hp).trans small.2
    rw [inv_eq_one_div,div_le_div_iff₀ pos hp]
    linarith [small.2]
  have cd : ContinuousOn D U := by
    intro z u
    obtain ⟨O,mem,lower⟩ := slope z u
    let C : ℝ≥0 := ⟨2/h z,div_nonneg (by norm_num) (regular z u).2.le⟩
    have bounded : LipschitzOnWith C D O := LipschitzOnWith.of_dist_le_mul lower
    exact (bounded.continuousOn.continuousAt mem).continuousWithinAt
  by_contra! stable
  have zero (q : ℂ) (qu : q∈U) : planeGradientSq h q=0 := by
    by_contra ne
    have positive : 0<planeGradientSq h q := lt_of_le_of_ne (by dsimp [planeGradientSq]; positivity) (Ne.symm ne)
    let a := planeGradientSq h q/2
    have ap : 0<a := half_pos positive
    have gh : ContinuousAt (planeGradientSq h) q :=
      (((planePartial_analyticAt (regular q qu).1 1).continuousAt.pow 2).add
        ((planePartial_analyticAt (regular q qu).1 I).continuousAt.pow 2))
    have gradBound : ∀ᶠ w in 𝓝 q, a<planeGradientSq h w :=
      gh.tendsto (Ioi_mem_nhds (half_lt_self positive))
    have distBound : ∀ᶠ w in 𝓝 q, D w<D q+1 :=
      (cd.continuousAt (ou.mem_nhds qu)).tendsto (Iio_mem_nhds (lt_add_one (D q)))
    have near : ∀ᶠ w in 𝓝 q,w∈U ∧ a<planeGradientSq h w ∧ D w<D q+1 :=
      (show ∀ᶠ w in 𝓝 q, w∈U from ou.mem_nhds qu).and (gradBound.and distBound)
    obtain ⟨δ,dp,close⟩ := Metric.mem_nhds_iff.mp near
    let K := closedBall q (δ/2)
    have Kc : IsCompact K := isCompact_closedBall _ _
    have ksubset : K⊆ball q δ := closedBall_subset_ball (half_lt_self dp)
    have ku : K⊆U := fun w hw => (close (ksubset hw)).1
    have positiveArea : 0<volume.real K := ENNReal.toReal_pos
      (ne_of_gt ((measure_ball_pos volume q (half_pos dp)).trans_le (measure_mono ball_subset_closedBall))) Kc.measure_ne_top
    let b := volume.real K*a
    have bp : 0<b := mul_pos positiveArea ap
    have lower : b≤∫ z in K, planeGradientSq h z := by
      have integrable : IntegrableOn (planeGradientSq h) K := by
        apply ContinuousOn.integrableOn_compact Kc
        intro z hz
        have H := (regular z (ku hz)).1
        exact (((planePartial_analyticAt H 1).continuousAt.pow 2).add
          ((planePartial_analyticAt H I).continuousAt.pow 2)).continuousWithinAt
      have mon := setIntegral_mono_on (integrableOn_const (C:=a) Kc.measure_ne_top) integrable Kc.measurableSet
        (fun z hz => (close (ksubset hz)).2.1.le)
      simpa only [setIntegral_const,smul_eq_mul,b] using mon
    let R := max (max 1 (D q+1)) (8*volume.real U/b+1)
    have r1 : 1≤R := (le_max_left _ _).trans (le_max_left _ _)
    have rp : 0<R := zero_lt_one.trans_le r1
    have large : 8*volume.real U/b<R := (lt_add_one _).trans_le (le_max_right _ _)
    have big := (div_lt_iff₀ bp).mp large
    have small := fcs_disk_gradient_mass_bound ou finite regular proper slope stable Kc ku rp
      (fun z hz => (close (ksubset hz)).2.2.le.trans ((le_max_right _ _).trans (le_max_left _ _)))
    have rhs : volume.real U*(8/R^2)=8*volume.real U/R^2 := by ring
    rw [rhs] at small
    have bound := (le_div_iff₀ (sq_pos_of_pos rp)).mp (lower.trans small)
    nlinarith [mul_nonneg (sub_nonneg.mpr r1) rp.le,mul_le_mul_of_nonneg_left
      (show R≤R^2 by nlinarith [mul_nonneg (sub_nonneg.mpr r1) rp.le]) bp.le]
  have df : EqOn (fderiv ℝ h) 0 U := by
    intro z hz
    have split := zero z hz
    dsimp [planeGradientSq] at split
    have a : planePartial 1 h z=0 := by nlinarith [sq_nonneg (planePartial I h z)]
    have b : planePartial I h z=0 := by nlinarith [sq_nonneg (planePartial 1 h z)]
    ext v
    rw [real_linear_complex_expansion]
    change v.re*planePartial 1 h z+v.im*planePartial I h z=0
    rw [a,b,mul_zero,mul_zero,add_zero]
  have constant (z : ℂ) (u : z∈U) : h z=h 0 :=
    ou.is_const_of_fderiv_eq_zero cv.isPreconnected
      (fun w hw => (regular w hw).1.differentiableAt.differentiableWithinAt) df u origin
  let T := D 0+(h 0)⁻¹
  have ev (z : ℂ) (u : z∈U) : D z≤T := by
    have dist := length z u 0 origin (h 0)⁻¹ (fun w hw => by rw [constant w (cv.segment_subset u origin hw)])
    have zi : ‖z‖<1 := by simpa only [U,mem_ball,dist_zero_right] using u
    rw [dist_zero_right,Real.dist_eq] at dist
    have b := mul_le_mul_of_nonneg_left zi.le (inv_nonneg.mpr (regular 0 origin).2.le)
    dsimp [T]
    linarith [le_abs_self (D z-D 0)]
  have eq : {z : ℂ | z∈ball (0:ℂ) 1 ∧ D z≤T}=U := Set.ext fun z => ⟨And.left,fun u => ⟨u,ev z u⟩⟩
  have closed : IsClosed U := eq ▸ (proper T).isClosed
  have one : (1:ℂ)∈closure U := by rw [show U=ball (0:ℂ) 1 from rfl,closure_ball _ one_ne_zero];simp
  rw [closed.closure_eq] at one
  simp [U] at one

end TwoAxisHelicoid.Paper
