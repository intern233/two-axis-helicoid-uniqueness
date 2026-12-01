import TwoAxisHelicoid.SmoothRadialDivision
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace TwoAxisHelicoid
open Complex Set Filter Metric Topology
open scoped Topology ContDiff

/-- A real analytic germ on the three-dimensional parameter space has
a globally smooth representative agreeing on an actual neighborhood. -/
theorem analytic_parameter_germ_smooth_representative {F : ℝ × ℂ → ℝ}
    {p : ℝ × ℂ} (analytic : AnalyticAt ℝ F p) :
    ∃ G : ℝ × ℂ → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 p] F := by
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp analytic.eventually_analyticAt
  let cutoff : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨fun q => cutoff q*F q,contDiff_iff_contDiffAt.mpr (fun q => ?_),?_⟩
  · by_cases member : q∈tsupport cutoff
    · rw [cutoff.tsupport_eq] at member
      exact cutoff.contDiff.contDiffAt.mul ((inside ((Metric.closedBall_subset_ball
        (show cutoff.rOut<r by dsimp [cutoff]; linarith)) member)).contDiffAt)
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with q vanishes
      change cutoff q=0 at vanishes
      simp only [vanishes,zero_mul]
  · filter_upwards [cutoff.eventuallyEq_one] with q one
    change cutoff q=1 at one
    simp only [one,one_mul]

/-- Local division by a real coordinate, with its actual derivative
at the coordinate hyperplane. The factor is constructed by integrating
the derivative of a smooth germ representative. -/
theorem analytic_germ_hyperplane_factor {F : ℝ × ℂ → ℝ} {b : ℂ}
    (analytic : AnalyticAt ℝ F (0,b))
    (vanishes : ∀ᶠ w in 𝓝 b, F (0,w)=0) :
    ∃ K : ℝ × ℂ → ℝ, ContDiff ℝ ∞ K ∧
      K (0,b)=fderiv ℝ F (0,b) (1,0) ∧
      ∀ᶠ p in 𝓝 (0,b), F p=p.1*K p := by
  obtain ⟨G,smooth,agrees⟩ := analytic_parameter_germ_smooth_representative analytic
  obtain ⟨smoothK,formula⟩ := smooth_radial_difference_quotient smooth
  let K := radialDifferenceQuotient G
  have value : K (0,b)=fderiv ℝ F (0,b) (1,0) := by
    have center : K (0,b)=fderiv ℝ G (0,b) (1,0) := by
      simp [K,radialDifferenceQuotient]
    exact center.trans (congrArg (fun D : (ℝ × ℂ) →L[ℝ] ℝ => D (1,0)) agrees.fderiv_eq)
  refine ⟨K,smoothK,value,?_⟩
  have zeroSlice : Tendsto (fun p : ℝ × ℂ => ((0:ℝ),p.2)) (𝓝 (0,b)) (𝓝 (0,b)) :=
    (continuous_const.prodMk continuous_snd).continuousAt.tendsto
  have second : Tendsto (fun p : ℝ × ℂ => p.2) (𝓝 (0,b)) (𝓝 b) :=
    continuous_snd.continuousAt.tendsto
  filter_upwards [agrees,zeroSlice.eventually agrees,second.eventually vanishes]
    with p equal slice zero
  calc
    F p=G p := equal.symm
    _=G (0,p.2)+p.1*K p := formula p.1 p.2
    _=p.1*K p := by rw [slice,zero,zero_add]

/-- A nonzero transverse derivative gives a factor of fixed sign on
a whole neighborhood. This does not assume a sign for the germ being
factored. -/
theorem analytic_germ_hyperplane_nonzero_factor {F : ℝ × ℂ → ℝ} {b : ℂ}
    (analytic : AnalyticAt ℝ F (0,b))
    (vanishes : ∀ᶠ w in 𝓝 b, F (0,w)=0)
    (transverse : fderiv ℝ F (0,b) (1,0)≠0) :
    ∃ K : ℝ × ℂ → ℝ, ContDiff ℝ ∞ K ∧ K (0,b)≠0 ∧
      (∀ᶠ p in 𝓝 (0,b), F p=p.1*K p) ∧
      (∀ᶠ p in 𝓝 (0,b), 0<K (0,b)*K p) := by
  obtain ⟨K,smooth,value,factor⟩ := analytic_germ_hyperplane_factor analytic vanishes
  have nonzero : K (0,b)≠0 := by rw [value]; exact transverse
  refine ⟨K,smooth,nonzero,factor,?_⟩
  exact continuousAt_const.eventually_lt
    ((smooth.continuous.const_mul (K (0,b))).continuousAt)
    (mul_self_pos.mpr nonzero)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.analytic_germ_hyperplane_nonzero_factor
