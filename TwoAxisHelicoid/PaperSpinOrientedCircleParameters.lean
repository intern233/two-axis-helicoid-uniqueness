import TwoAxisHelicoid.PaperSpinCoorientedSaddleComponentLifts
import TwoAxisHelicoid.PaperSpinExteriorArcInterpolation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinReversedEmbeddedCircle (u:SpinEmbeddedCircle Y):SpinEmbeddedCircle Y := by
  let U:=circleRealParameter u.curve.map
  let m:C(OrientationCircle,Y):= u.curve.map.comp ⟨fun q=> -q,continuous_neg⟩
  have eq:circleRealParameter m=fun t:ℝ=>U (-t):=by ext t;exact congrArg u.curve.map (AddCircle.coe_neg (p:=1) (x:=t)).symm
  have reg (t:ℝ):SmoothRegularSurfaceGerm (circleRealParameter m) t:=by
    rw [eq]
    have hg:SmoothRegularSurfaceGerm U (-t):=⟨u.smooth _,u.curve.regular _⟩
    exact hg.reparam (g:=fun x:ℝ=> -x) contDiffAt_id.neg (by have eq:deriv (fun x:ℝ=> -x) t= -1:=(hasDerivAt_id' t).neg.deriv;rw [eq];norm_num)
  refine ⟨⟨m,fun t=>(reg t).smooth.of_le (by simp),fun t=>(reg t).regular⟩,fun t=>(reg t).smooth,?_⟩
  exact u.injective.comp neg_injective

def spinChooseCircleOrientation (reverse:Bool) (u:SpinEmbeddedCircle Y):SpinEmbeddedCircle Y:=
  if reverse then spinReversedEmbeddedCircle u else u

def spinOrientParameter (reverse:Bool) (g:ℝ→ℝ) (t:ℝ):ℝ := if reverse then -(g t) else g t

theorem spin_choice_preserves_parameter (r:Bool) (u:SpinEmbeddedCircle Y) (g:ℝ→ℝ) (t:ℝ):
    (spinChooseCircleOrientation r u).curve.map (spinOrientParameter r g t:OrientationCircle)=u.curve.map (g t:OrientationCircle) := by
  cases r
  · rfl
  · change u.curve.map (-((-(g t):ℝ):OrientationCircle))=_
    rw [AddCircle.coe_neg,neg_neg]

theorem spin_choice_preserves_range (r:Bool) (u:SpinEmbeddedCircle Y):
    range (spinChooseCircleOrientation r u).curve.map=range u.curve.map := by
  cases r
  · rfl
  · ext x;constructor
    · rintro ⟨q,rfl⟩;exact ⟨-q,rfl⟩
    · rintro ⟨q,rfl⟩;exact ⟨-q,congrArg u.curve.map (neg_neg q)⟩

theorem spin_parameter_sign_normalization {g:ℝ→ℝ} {l r b:ℝ} (inside:b∈Ioo l r)
    (alt:StrictMonoOn g (Icc l r) ∨ StrictAntiOn g (Icc l r))
    (nz:∀t∈Ioo l r,ContDiffAt ℝ ∞ g t ∧ deriv g t≠0) (flip:Bool)
    (choice:flip=true ↔ deriv g b<0) :
    StrictMonoOn (spinOrientParameter flip g) (Icc l r) ∧
      ∀t∈Ioo l r,ContDiffAt ℝ ∞ (spinOrientParameter flip g) t ∧ 0<deriv (spinOrientParameter flip g) t := by
  have nh {t:ℝ} (q:t∈Ioo l r):Icc l r∈𝓝 t := mem_of_superset (Ioo_mem_nhds q.1 q.2) Ioo_subset_Icc_self
  have plus (hp:StrictMonoOn g (Icc l r)) {t:ℝ} (q:t∈Ioo l r):0<deriv g t:=by
    have m:=hp.monotoneOn.derivWithin_nonneg (x:=t)
    rw [derivWithin_of_mem_nhds (nh q)] at m
    exact lt_of_le_of_ne m (nz t q).2.symm
  have minus (hp:StrictAntiOn g (Icc l r)) {t:ℝ} (q:t∈Ioo l r):deriv g t<0:=by
    have m:=hp.antitoneOn.derivWithin_nonpos (x:=t)
    rw [derivWithin_of_mem_nhds (nh q)] at m
    exact lt_of_le_of_ne m (nz t q).2
  cases flip
  · have dp:¬deriv g b<0:=fun z=>Bool.noConfusion (choice.mpr z)
    have m:=alt.resolve_right (fun bad=>dp (minus bad inside))
    exact ⟨m,fun t ht=>⟨(nz t ht).1,plus m ht⟩⟩
  · have dm:=choice.mp rfl
    have n:=alt.resolve_left (fun bad=>(plus bad inside).not_gt dm)
    refine ⟨fun x hx y hy xy=>neg_lt_neg (n hx hy xy),?_⟩
    intro t ht
    refine ⟨(nz t ht).1.neg,?_⟩
    have d:=((nz t ht).1.differentiableAt (by simp)).hasDerivAt.neg.deriv
    change 0<deriv (-g) t
    rw [d];exact neg_pos.mpr (minus n ht)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_parameter_sign_normalization
