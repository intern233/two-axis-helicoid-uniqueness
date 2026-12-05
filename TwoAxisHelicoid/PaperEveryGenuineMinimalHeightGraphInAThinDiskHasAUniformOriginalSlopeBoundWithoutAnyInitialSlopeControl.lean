import TwoAxisHelicoid.MinimalGraphConformalDisk
import TwoAxisHelicoid.FiniteGaussPositiveHeight
import TwoAxisHelicoid.PaperTwoLinesGeometry
import TwoAxisHelicoid.TubeChartShape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- Interior slope estimate on a true classical minimal graph. It uses
only the disk, the minimal equation and its height oscillation; no prior
gradient or curvature estimate appears in the hypotheses. -/
theorem every_minimal_graph_with_small_relative_height_oscillation_on_a_disk_has_small_cartesian_slope_at_the_center
    {u:ℂ→ℝ}{a:ℂ}{R H:ℝ}(rp:0<R)(hp:0<H)(thin:1024*H≤R)
    (smooth:∀z∈ball a R,ContDiffAt ℝ ∞ u z)
    (minimal:∀z∈ball a R,MinimalGraphEquation u z)
    (height:∀z∈ball a (R/2),|u z-u a|<H) :
    ∀v:ℂ,|fderiv ℝ u a v|≤(1024*H/R)*‖v‖:=by
  obtain ⟨φ,G,center,analytic,data⟩:=minimal_graph_actual_conformal_disk rp smooth minimal
  let X:=euclideanGraph u ∘ φ
  let F:=fun z:ℂ=>X z-X 0
  have zero:(0:ℂ)∈ball 0 (R/64):=mem_ball_self (by positivity)
  have diff(z:ℂ)(hz:z∈ball 0 (R/64)):
      HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z:=(data z hz).2.2.2
  have dF(z:ℂ)(hz:z∈ball 0 (R/64)):
      HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z:=(diff z hz).sub_const _
  let e:=coordinateToEuclidean (![0,0,1]:Fin 3→ℝ)
  have proj(v:Fin 3→ℝ):inner ℝ e (coordinateToEuclidean v)=v 2:=by
    change inner ℝ (coordinateToEuclidean _) (coordinateToEuclidean v)=_
    rw [tube_coordinate_dot];simp [dotProduct,Fin.sum_univ_three]
  have high(z:ℂ)(hz:z∈ball 0 (R/64)):0 < inner ℝ e (coordinateToEuclidean (F z))+H:=by
    rw [proj]
    change 0<(u (φ z)-u (φ 0))+H
    rw [center]
    linarith only [(abs_lt.mp (height (φ z) (data z hz).1)).1]
  have ga:=smooth a (mem_ball_self rp)
  have du:=ga.differentiableAt (by simp)
  have dφ:=(data 0 zero).2.2.1.differentiableAt (by simp)
  have graph:=(euclideanGraph_contDiffAt ga).differentiableAt (by simp)
  have dg:DifferentiableAt ℝ (euclideanGraph u) (φ 0):=center.symm ▸ graph
  have comp:fderiv ℝ X 0=(fderiv ℝ (euclideanGraph u) a).comp (fderiv ℝ φ 0):=by
    rw [←center];exact fderiv_comp _ dg dφ
  have inj:Injective (fderiv ℝ φ 0):=by
    have ir:=((actual_finite_gauss_primitive_regular isOpen_ball analytic diff).2.2 0 zero).1
    intro v w eq
    apply ir
    rw [comp];exact congrArg (fderiv ℝ (euclideanGraph u) a) eq
  have onto:=LinearMap.surjective_of_injective (f:=(fderiv ℝ φ 0).toLinearMap) inj
  let b:=512*H/R
  have bp:0<b:=by dsimp [b];positivity
  have bs:b≤1/2:=(div_le_iff₀ rp).mpr (by linarith only [thin])
  intro v
  obtain ⟨w,hw⟩:=onto v
  change fderiv ℝ φ 0 w=v at hw
  have grad:=finite_gauss_positive_height_tangent_bound (R:=R/64) (by positivity) (F:=F) (by dsimp [F];abel) analytic dF e high w
  have df:fderiv ℝ F 0=fderiv ℝ X 0:=(dF 0 zero).fderiv.trans (diff 0 zero).fderiv.symm
  rw [df,comp,ContinuousLinearMap.comp_apply,hw,proj,euclideanGraph_fderiv du] at grad
  let k:=fderiv ℝ u a v
  have g:|k|≤b*‖coordinateToEuclidean (![v.re,v.im,k]:Fin 3→ℝ)‖:=by
    change |k|≤(8*H/(R/64))*‖coordinateToEuclidean (![v.re,v.im,k]:Fin 3→ℝ)‖ at grad
    convert grad using 1
    dsimp only [b];ring
  have size:‖coordinateToEuclidean (![v.re,v.im,k]:Fin 3→ℝ)‖≤‖v‖+|k|:=by
    have sq:=norm_coord_sq (![v.re,v.im,k]:Fin 3→ℝ)
    change ‖coordinateToEuclidean (![v.re,v.im,k]:Fin 3→ℝ)‖^2=v.re^2+v.im^2+k^2 at sq
    have plane:=Complex.sq_norm v
    rw [Complex.normSq_apply] at plane
    apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (abs_nonneg _))
    nlinarith only [sq,plane,sq_abs k,mul_nonneg (norm_nonneg v) (abs_nonneg k)]
  have total:=g.trans (mul_le_mul_of_nonneg_left size bp.le)
  have half:=mul_le_mul_of_nonneg_right bs (abs_nonneg k)
  have final:|k|≤(2*b)*‖v‖:=by linarith only [total,half]
  convert final using 1
  dsimp only [b];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_minimal_graph_with_small_relative_height_oscillation_on_a_disk_has_small_cartesian_slope_at_the_center

