import TwoAxisHelicoid.PaperLogRectanglePhysicalVolume
import TwoAxisHelicoid.PaperLogarithmicMultigraphHeightIncrement
import TwoAxisHelicoid.PaperNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold

/-- At a nonzero curvature blowup point genuine embedded multigraphs yield
arbitrarily large area ratios in arbitrarily small *fixed* physical balls.
The test radius may depend on the requested number of turns. -/
theorem raw_singular_points_have_large_fixed_ball_area_ratios
    (s:PaperSurface) (a:ℕ→ℝ) (ap:∀i,0<a i) (shr:Tendsto a atTop (𝓝 0))
    {x:E3} (xn:x≠0)
    (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (N:ℕ) (Np:0<N) (R:ℝ) (Rp:0<R) :
    ∃c:ℝ,0<c ∧ 6*c≤R ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal (c^2*Real.log 2*(2*Real.pi*N)) ≤ s.rescaledPhysicalArea a i (ball x (6*c)) := by
  let ε:ℝ:=(1+2*Real.pi*N)⁻¹
  have ep:0<ε:=by dsimp [ε];positivity
  obtain ⟨_,_,base⟩:=paper_uniform_anchored_singular_multigraph_radius s a ap shr ep Np
  obtain ⟨L,Lp,_,each⟩:=base xn blowup
  let c:=min (L/3) (R/6)
  have cp:0<c:=lt_min (by positivity) (by positivity)
  have lc:2*c≤L:=by linarith [min_le_left (L/3) (R/6)]
  have rc:6*c≤R:=by linarith [min_le_right (L/3) (R/6)]
  refine ⟨c,cp,rc,?_⟩
  filter_upwards [each (c/2) (half_pos cp)] with i dat
  obtain ⟨p,lo,hi,T,φ,u,α,near,lp,ls,_,outer,g,inj,z,zmem,zr,zu⟩:=dat
  have low:lo≤c:=ls.le.trans (half_le_self cp.le)
  have hb:=true_multigraph_area_on_log_rectangle (ap i) g inj cp lp low (lc.trans outer)
  let U:=almostFlatLogRegion c (2*c) α N
  let X:=fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)
  have sub:φ '' U⊆X ⁻¹' ball x (6*c):=by
    rintro _ ⟨w,hw,rfl⟩
    have wm:w∈almostFlatLogRegion lo hi α N:=
      ⟨(Real.log_le_log lp low).trans_lt hw.1,hw.2.1.trans_le (Real.log_le_log (by positivity) (lc.trans outer)),hw.2.2⟩
    have wr0:c<Real.exp w.re:=(Real.log_lt_iff_lt_exp cp).mp hw.1
    have wr:Real.exp w.re<2*c:=(Real.lt_log_iff_exp_lt (by positivity)).mp hw.2.1
    have dz:=actual_multigraph_polar_height_increment g lp (lp.trans_le (low.trans ((by linarith : c≤2*c).trans (lc.trans outer)))) ep.le zmem wm
    have ang:|w.im-z.im|≤2*Real.pi*N:=by
      apply abs_le.mpr
      constructor <;> linarith [wm.2.2.1,wm.2.2.2,zmem.2.2.1,zmem.2.2.2]
    have re:Real.exp z.re≤Real.exp w.re:=zr.le.trans ((half_le_self cp.le).trans wr0.le)
    have rise:|Real.exp w.re-Real.exp z.re|≤Real.exp w.re:=by
      rw [abs_of_nonneg (sub_nonneg.mpr re)];linarith [Real.exp_pos z.re]
    have sum:ε*(Real.exp w.re)+(ε*Real.exp w.re)*(2*Real.pi*N)=Real.exp w.re:=by
      dsimp [ε];field_simp [(by positivity:0<(1:ℝ)+2*Real.pi*N).ne']
    have height:|u w|<c/2+2*c:=by
      have step:=add_le_add (mul_le_mul_of_nonneg_left rise ep.le)
        (mul_le_mul (mul_le_mul_of_nonneg_left re ep.le) ang (abs_nonneg _) (mul_nonneg ep.le (Real.exp_pos _).le))
      have diff:=dz.trans (step.trans_eq sum)
      have triangle:=abs_sub_le (u w) (u z) 0
      simp only [sub_zero] at triangle
      linarith
    have eq:X (φ w)-X p=coordinateToEuclidean (T.symm ![(exp w).re,(exp w).im,u w]):=by
      have gr:=congrArg T.symm (g.graph w wm)
      rw [T.symm_apply_apply] at gr
      rw [←show coordinateToEuclidean (a i • s.position (φ w)-a i • s.position p)=X (φ w)-X p by simp [X]]
      exact congrArg coordinateToEuclidean gr
    have len:=orthogonal_frame_graph_norm_squared g.orthogonal (exp w) (u w)
    rw [←eq,Complex.norm_exp] at len
    have bound:‖X (φ w)-X p‖≤Real.exp w.re+|u w|:=by
      apply le_of_sq_le_sq _ (add_nonneg (Real.exp_pos _).le (abs_nonneg _))
      rw [len];nlinarith only [sq_abs (u w),mul_nonneg (Real.exp_pos w.re).le (abs_nonneg (u w))]
    change dist (X (φ w)) x<6*c
    have tri:=dist_triangle (X (φ w)) (X p) x
    rw [dist_eq_norm (X (φ w)) (X p)] at tri
    change dist (X p) x<c/2 at near
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_left (measure_mono sub) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_points_have_large_fixed_ball_area_ratios
