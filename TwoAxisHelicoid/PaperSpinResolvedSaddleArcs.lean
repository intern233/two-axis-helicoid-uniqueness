import TwoAxisHelicoid.PaperSpinSaddleLocalizedResolutions
import TwoAxisHelicoid.PaperSpinSaddleGraphJets
import TwoAxisHelicoid.PaperSpinEmbeddedArcLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinSaddleAxisJet (a e:ℝ) (i:Bool) (t:ℝ):ℂ × ℂ :=
  if i then spinSaddlePositiveJet a e t else spinSaddleNegativeJet a e t

theorem spin_saddle_axis_jet_derivative {a e:ℝ} (ap:0<a) (ep:0<e) (i:Bool) (t:ℝ):
    HasDerivAt (fun r:ℝ=>(spinSaddleAxisJet a e i r).1) (spinSaddleAxisJet a e i t).2 t ∧
    ContDiff ℝ ∞ (fun r:ℝ=>(spinSaddleAxisJet a e i r).1) := by
  have sg:=spinSaddleGraph_smooth ap ep
  have dg:=((sg.differentiable (by simp) t).hasDerivAt).ofReal_comp
  have dr:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t := by simpa only [ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have c1:ContDiff ℝ ∞ Complex.ofRealCLM:=Complex.ofRealCLM.contDiff
  have c2:=c1.comp sg
  cases i
  · exact ⟨dr.add (dg.mul_const I),c1.add (c2.mul contDiff_const)⟩
  · refine ⟨?_,c2.add (c1.mul contDiff_const)⟩
    have hP:=dg.add (dr.mul_const I)
    rw [one_mul] at hP
    exact hP

theorem spin_saddle_axis_jet_bound {a e t:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2) (st:|t|≤4*a) (i:Bool) :
    ‖(spinSaddleAxisJet a e i t).1‖<7*a ∧ (spinSaddleAxisJet a e i t).2≠0 := by
  have eq:=spinSaddleGraph_square ap ep t
  have t2:=mul_self_le_mul_self (abs_nonneg t) st
  have e2:=mul_le_of_le_one_right ep.le (spinSaddleBump_bounds a t).2
  have size (z:ℂ) (hz:‖z‖^2=(spinSaddleGraph a e t)^2+t^2):‖z‖<7*a := by
    by_contra! bad
    have b:=mul_self_le_mul_self (show 0≤7*a by positivity) bad
    nlinarith [sq_abs t,sq_pos_of_pos ap]
  cases i
  · refine ⟨size _ ?_,?_⟩
    · rw [Complex.sq_norm,Complex.normSq_apply];simp [spinSaddleAxisJet,spinSaddleNegativeJet,pow_two,add_comm]
    · intro z;have bad:=congrArg Complex.re z;simp [spinSaddleAxisJet,spinSaddleNegativeJet] at bad
  · refine ⟨size _ ?_,?_⟩
    · rw [Complex.sq_norm,Complex.normSq_apply];simp [spinSaddleAxisJet,spinSaddlePositiveJet,pow_two]
    · intro z;have bad:=congrArg Complex.im z;simp [spinSaddleAxisJet,spinSaddlePositiveJet] at bad

def spinSaddlePhysicalArm (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (a e:ℝ) (i n:Bool) (t:ℝ):Y :=
  c.symm (if n then -(spinSaddleAxisJet a e i t).1 else (spinSaddleAxisJet a e i t).1)

theorem spin_saddle_physical_arm_geometry {f:Y→ℝ} {a e h R:ℝ} (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (disk:c.target=ball 0 R) (ap:0<a) (ep:0<e) (ea:e≤a^2) (small:7*a<R) (i n:Bool) :
    let A:=spinSaddlePhysicalArm c a e i n
    ContinuousOn A (Icc (-(4*a)) (4*a)) ∧ InjOn A (Icc (-(4*a)) (4*a)) ∧
    (∀t∈Icc (-(4*a)) (4*a),A t∈spinSaddleResolvedFiber f h c a e i) ∧
    ∀t∈Icc (-(4*a)) (4*a),SmoothRegularSurfaceGerm A t := by
  intro A
  let B (t:ℝ):=if n then -(spinSaddleAxisJet a e i t).1 else (spinSaddleAxisJet a e i t).1
  have sb:ContDiff ℝ ∞ B := by cases n;exact (spin_saddle_axis_jet_derivative ap ep i 0).2;exact (spin_saddle_axis_jet_derivative ap ep i 0).2.neg
  have db (t:ℝ) (st:t∈Icc (-(4*a)) (4*a)):deriv B t≠0 := by
    have nonzero:=(spin_saddle_axis_jet_bound ap ep ea (abs_le.mpr st) i).2
    have der:=(spin_saddle_axis_jet_derivative ap ep i t).1
    cases n
    · exact der.deriv ▸ nonzero
    · exact der.neg.deriv ▸ neg_ne_zero.mpr nonzero
  have tgt (t:ℝ) (st:t∈Icc (-(4*a)) (4*a)):B t∈c.target := by
    rw [disk,mem_ball,dist_zero_right]
    have m:=(spin_saddle_axis_jet_bound ap ep ea (abs_le.mpr st) i).1.trans small
    cases n
    · exact m
    · simpa only [B,ite_true,norm_neg] using m
  have coord (t:ℝ) (st:t∈Icc (-(4*a)) (4*a)):c (A t)=B t :=c.right_inv (tgt t st)
  have sm (t:ℝ) (st:t∈Icc (-(4*a)) (4*a)):ContMDiffAt 𝓘(ℝ) Rplane ∞ A t :=
    ((c.contMDiffOn_invFun _ (tgt t st)).contMDiffAt (c.open_target.mem_nhds (tgt t st))).comp t sb.contMDiff.contMDiffAt
  refine ⟨fun t st=>(sm t st).continuousAt.continuousWithinAt,?_,?_,?_⟩
  · intro t ht r hr same
    have eq: B t=B r := (coord t ht).symm.trans ((congrArg c same).trans (coord r hr))
    cases i <;> cases n
    · simpa [B,spinSaddleAxisJet,spinSaddleNegativeJet] using congrArg Complex.re eq
    · simpa [B,spinSaddleAxisJet,spinSaddleNegativeJet] using congrArg Complex.re eq
    · simpa [B,spinSaddleAxisJet,spinSaddlePositiveJet] using congrArg Complex.im eq
    · simpa [B,spinSaddleAxisJet,spinSaddlePositiveJet] using congrArg Complex.im eq
  · intro t st
    apply Or.inr
    refine ⟨c.map_target (tgt t st),?_⟩
    rw [coord t st]
    cases i <;> cases n <;> simp [B,spinSaddleAxisJet,spinSaddlePositiveJet,spinSaddleNegativeJet,spin_saddle_graph_even]
  · intro t st
    refine ⟨sm t st,?_⟩
    let y:=A t
    let d:=chartAt ℂ y
    have ad:y∈d.source:=mem_chart_source ℂ _
    have sc:ContDiffAt ℝ ∞ (c ∘ d.symm) (d y) := by
      have cn:ContMDiffAt Rplane Rplane ∞ c (d.symm (d y)) := by rw [d.left_inv ad];exact (c.contMDiffOn_toFun _ (c.map_target (tgt t st))).contMDiffAt (c.open_source.mem_nhds (c.map_target (tgt t st)))
      exact (cn.comp (d y) (smoothSurfaceChartInverse_at _ (d.map_source ad))).contDiffAt
    have sd:ContDiffAt ℝ ∞ (d ∘ A) t := ((smoothSurfaceChart_at _ ad).comp t (sm t st)).contDiffAt
    have germ:B =ᶠ[𝓝 t] (c ∘ d.symm) ∘ (d ∘ A) := by
      filter_upwards [sb.continuous.continuousAt (c.open_target.mem_nhds (tgt t st)),(sm t st).continuousAt (d.open_source.mem_nhds ad)] with x bx ax
      change B x=c (d.symm (d (A x)))
      rw [d.left_inv ax];exact (c.right_inv bx).symm
    intro zero
    have v := (sc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (sd.differentiableAt (by simp)).hasDerivAt
    have out:deriv B t=fderiv ℝ (c ∘ d.symm) (d y) (deriv (d ∘ A) t) := (v.congr_of_eventuallyEq germ).deriv
    rw [show deriv (d ∘ A) t=0 from zero,map_zero] at out
    exact db t st out
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_physical_arm_geometry
