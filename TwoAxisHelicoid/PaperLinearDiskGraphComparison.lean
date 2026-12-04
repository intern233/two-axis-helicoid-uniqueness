import TwoAxisHelicoid.PaperGraphEllipticInteriorMinimum
import TwoAxisHelicoid.PaperDiskRadialLimitExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped NNReal ContDiff

theorem diskGraphEllipticOperator_sub_multiple (p q a b t : ℝ)
    {f h : ℂ → ℝ} {z : ℂ} (sf : ContDiffAt ℝ 2 f z) (sh : ContDiffAt ℝ 2 h z) :
    diskGraphEllipticOperator p q a b (fun w => f w-t*h w) z =
      diskGraphEllipticOperator p q a b f z - t*diskGraphEllipticOperator p q a b h z := by
  let F (w:ℂ) := f w-t*h w
  have first {y:ℂ} (ff : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) :
      fderiv ℝ F y = fderiv ℝ f y-t • fderiv ℝ h y := (ff.hasFDerivAt.sub (hh.hasFDerivAt.const_smul t)).fderiv
  have germ : fderiv ℝ F =ᶠ[𝓝 z] (fun w => fderiv ℝ f w-t • fderiv ℝ h w) := by
    filter_upwards [sf.eventually (by norm_num),sh.eventually (by norm_num)] with w fw hw
    exact first (fw.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero)
  have second : fderiv ℝ (fderiv ℝ F) z = fderiv ℝ (fderiv ℝ f) z-t • fderiv ℝ (fderiv ℝ h) z := by
    have df := (sf.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
    have dh := (sh.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
    exact ((df.hasFDerivAt.sub (dh.hasFDerivAt.const_smul t)).congr_of_eventuallyEq germ).fderiv
  change diskGraphEllipticOperator p q a b F z = _
  simp only [diskGraphEllipticOperator,second,first (sf.differentiableAt two_ne_zero) (sh.differentiableAt two_ne_zero),
    _root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  ring

/-- A positive Lipschitz solution in the open disk dominates a fixed
radial barrier. Coefficients need only obey a uniform size bound there;
no second derivative or PDE at boundary points is used. -/
theorem open_disk_graph_elliptic_barrier_comparison {c : ℂ} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (f : ℂ → ℝ) {B : ℝ≥0} (lf : LipschitzOnWith B f (ball c r))
    (pos : ∀ z ∈ ball c r, 0 < f z)
    (eqn : ∀ z ∈ ball c r, r/2 < dist z c →
      ContDiffAt ℝ 2 f z ∧ ∃ p q a b : ℝ, 2+p^2+q^2+ |a| *r+ |b| *r ≤ K ∧
        diskGraphEllipticOperator p q a b f z = 0) :
    ∃ k t : ℝ, 0 < k ∧ 0 < t ∧ ∀ z ∈ ball c r, r/2 ≤ dist z c →
      t*planarRadialBarrier c k r z ≤ f z := by
  obtain ⟨k,kp,strict⟩ := positive_diskGraphEllipticOperator_barrier c hr hK
  let h := planarRadialBarrier c k r
  have smooth (z:ℂ) : ContDiffAt ℝ 2 h z := (planarRadialBarrier_analytic c z k r).contDiffAt
  obtain ⟨g,lg,agree⟩ := lf.extend_real
  have closedPositive {z:ℂ} (hz:z∈closedBall c r) : 0 ≤ g z := by
    apply ge_of_tendsto' (lg.continuous.tendsto z |>.comp (diskRadialApproach_tendsto c z))
    intro n
    have inside:=diskRadialApproach_mem hr hz n
    exact (pos _ inside).le.trans_eq (agree inside)
  have into : sphere c (r/2) ⊆ ball c r := fun z hz => (mem_sphere.mp hz).trans_lt (half_lt_self hr)
  obtain ⟨y,ys,low⟩ := (isCompact_sphere c (r/2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (half_pos hr).le) (f:=g) lg.continuous.continuousOn
  let t:=g y
  have tp : 0<t := (pos y (into ys)).trans_eq (agree (into ys))
  let S := {z : ℂ | r/2 ≤ dist z c} ∩ closedBall c r
  have cp : IsCompact S := (isCompact_closedBall c r).inter_left (isClosed_le continuous_const (continuous_id.dist continuous_const))
  let v (z:ℂ) := g z-t*h z
  have cont : Continuous v := lg.continuous.sub (continuous_const.mul (continuous_iff_continuousAt.mpr (fun z => (smooth z).continuousAt)))
  refine ⟨k,t,kp,tp,?_⟩
  intro z hz inr
  by_contra! bad
  have neg : v z < 0 := by dsimp [v];rw [← agree hz];linarith
  obtain ⟨w,hw,loww⟩ := cp.exists_isMinOn ⟨z,inr,ball_subset_closedBall hz⟩ cont.continuousOn
  have wneg := (loww ⟨inr,ball_subset_closedBall hz⟩).trans_lt neg
  have edge_in : r/2 < dist w c := by
    apply lt_of_le_of_ne hw.1
    intro edge
    have hs : w∈sphere c (r/2) := mem_sphere.mpr edge.symm
    have hb : h w ≤ 1 := by
      rw [show h w = _ from planarRadialBarrier_value c w k r]
      exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (dist w c)]))
    exact (not_lt_of_ge (sub_nonneg.mpr ((mul_le_of_le_one_right tp.le hb).trans (low hs)))) wneg
  have edge_out : dist w c < r := by
    apply lt_of_le_of_ne hw.2
    intro edge
    have zero : h w=0 := by rw [show h w=_ from planarRadialBarrier_value c w k r,edge,sub_self]
    change g w-t*h w<0 at wneg
    rw [zero,mul_zero,sub_zero] at wneg
    exact (closedPositive hw.2).not_gt wneg
  have hin : w ∈ ball c r := edge_out
  have small : S ∈ 𝓝 w := mem_of_superset (inter_mem
    ((show IsOpen {x : ℂ | r/2 < dist x c} from isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (show w ∈ {x : ℂ | r/2 < dist x c} from edge_in))
    (isOpen_ball.mem_nhds hin)) (fun u hu => ⟨(show r/2 < dist u c from hu.1).le,ball_subset_closedBall hu.2⟩)
  have near : v =ᶠ[𝓝 w] (fun x => f x-t*h x) := by
    filter_upwards [isOpen_ball.mem_nhds hin] with x hx
    exact congrArg (fun y=>y-t*h x) (agree hx).symm
  have mn : IsLocalMin (fun x=>f x-t*h x) w := (loww.isLocalMin small).congr near
  obtain ⟨sf,p,q,a,b,bd,ef⟩ := eqn w hin edge_in
  have nonneg := diskGraphEllipticOperator_nonnegative_at_local_minimum p q a b (sf.sub (contDiffAt_const.mul (smooth w))) mn
  rw [diskGraphEllipticOperator_sub_multiple _ _ _ _ _ sf (smooth w),ef,zero_sub] at nonneg
  exact (not_le_of_gt (mul_pos tp (strict w hw.1 hw.2 p q a b bd))) (neg_nonneg.mp nonneg)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.open_disk_graph_elliptic_barrier_comparison
