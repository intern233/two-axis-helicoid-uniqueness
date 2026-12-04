import TwoAxisHelicoid.PaperSpinEmbeddedSegmentCycles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinSaddleInnerSegment (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (disk:c.target=ball 0 R) (small:7*a<R) (i n:Bool):SpinSmoothSegment Y :=by
  let A:=spinSaddlePhysicalArm c a e i n
  obtain ⟨_,_,_,regular⟩:=spin_saddle_physical_arm_geometry (f:=fun _=>0) (h:=0) c disk ap ep ea small i n
  refine ⟨6*a,by positivity,fun t=>A (-(3*a)+t),?_⟩
  intro t ht
  have w: -(3*a)+t∈Icc (-(4*a)) (4*a):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have d:deriv (fun t:ℝ=> -(3*a)+t) t=1:=((hasDerivAt_id t).const_add _).deriv
  exact (regular _ w).reparam (g:=fun t:ℝ=> -(3*a)+t) (contDiffAt_const.add contDiffAt_id) (by rw [d];norm_num)

def SpinExteriorArc.segment {a:ℝ} {A B:ℝ→Y} (P:SpinExteriorArc A B a):SpinSmoothSegment Y :=
  ⟨1,zero_lt_one,P.path,P.regular⟩

theorem spin_saddle_inner_segment_geometry (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (disk:c.target=ball 0 R) (small:7*a<R) (i n:Bool):
    let A:=spinSaddlePhysicalArm c a e i n
    let U:=spinSaddleInnerSegment c ap ep ea disk small i n
    U.support=A '' Icc (-(3*a)) (3*a) ∧ U.interiorTrace=A '' Ioo (-(3*a)) (3*a) ∧
      InjOn U.path (Icc 0 U.duration) :=by
  intro A U
  obtain ⟨_,inj,_,_⟩:=spin_saddle_physical_arm_geometry (f:=fun _=>0) (h:=0) c disk ap ep ea small i n
  have d:U.duration=6*a:=rfl
  have ut (t:ℝ):U.path t=A (-(3*a)+t):=rfl
  refine ⟨?_,?_,?_⟩
  · ext y;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨-(3*a)+t,⟨by linarith [ht.1],by have h:t≤6*a:=ht.2;linarith⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x+3*a,⟨by linarith [hx.1],by rw [d];linarith [hx.2]⟩,(ut _).trans (congrArg A (by ring))⟩
  · ext y;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨-(3*a)+t,⟨by linarith [ht.1],by have h:t<6*a:=ht.2;linarith⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x+3*a,⟨by linarith [hx.1],by rw [d];linarith [hx.2]⟩,(ut _).trans (congrArg A (by ring))⟩
  · intro x hx y hy eq
    have inside {t:ℝ} (ht:t∈Icc 0 U.duration): -(3*a)+t∈Icc (-(4*a)) (4*a):=⟨by linarith [ht.1],by have h:t≤6*a:=ht.2;linarith⟩
    have same:=inj (inside hx) (inside hy) eq
    linarith

theorem spin_inner_matches_exterior (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (disk:c.target=ball 0 R) (small:7*a<R) (i n m:Bool) (P:SpinExteriorArc (spinSaddlePhysicalArm c a e i n) (spinSaddlePhysicalArm c a e i m) a):
    (spinSaddleInnerSegment c ap ep ea disk small i n).Matches P.segment ∧
      P.segment.Matches (spinSaddleInnerSegment c ap ep ea disk small i m) :=by
  constructor
  · filter_upwards [P.leftGerm] with t ht
    change spinSaddlePhysicalArm c a e i n (-(3*a)+(6*a+t))=P.path t
    rw [ht];congr 1;ring
  · have shift:Tendsto (fun t:ℝ=>1+t) (𝓝 0) (𝓝 1):=by
      simpa only [ContinuousAt,add_zero] using (continuous_const.add continuous_id).continuousAt (f:=fun t:ℝ=>1+t) (x:=0)
    filter_upwards [P.rightGerm.comp_tendsto shift] with t ht
    change P.path (1+t)=spinSaddlePhysicalArm c a e i m (-(3*a)+t)
    exact ht.trans (congrArg (spinSaddlePhysicalArm c a e i m) (show -(3*a)+(1+t-1)= -(3*a)+t by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_inner_matches_exterior
