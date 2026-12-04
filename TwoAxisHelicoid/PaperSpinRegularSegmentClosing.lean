import TwoAxisHelicoid.PaperSpinRegularSegmentJoin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

namespace SpinSmoothSegment
theorem join_initial_germ (P Q:SpinSmoothSegment Y) (m:P.Matches Q) :
    (P.join Q m).path=ᶠ[𝓝 0] P.path :=P.concat_germ_left Q m P.positive.le

theorem join_terminal_germ (P Q:SpinSmoothSegment Y) (m:P.Matches Q) :
    (fun t=> (P.join Q m).path ((P.join Q m).duration+t))=ᶠ[𝓝 0] (fun t=>Q.path (Q.duration+t)) :=by
  have shift:Tendsto (fun t:ℝ=>P.duration+Q.duration+t) (𝓝 0) (𝓝 (P.duration+Q.duration)):=by
    simpa only [ContinuousAt,add_zero] using (continuous_const.add continuous_id).continuousAt (f:=fun t:ℝ=>P.duration+Q.duration+t) (x:=0)
  have before:P.duration≤P.duration+Q.duration:=by linarith [Q.positive]
  filter_upwards [(P.concat_germ_right Q m before).comp_tendsto shift] with t ht
  apply ht.trans;exact congrArg Q.path (by ring)

theorem matches_after_join {P Q R:SpinSmoothSegment Y} (m:P.Matches Q) (n:Q.Matches R) :
    (P.join Q m).Matches R := (P.join_terminal_germ Q m).trans n

theorem matches_before_join {P Q R:SpinSmoothSegment Y} (m:P.Matches Q) (n:Q.Matches R) :
    P.Matches (Q.join R n) := m.trans (Q.join_initial_germ R n).symm

theorem close (P:SpinSmoothSegment Y) (m:P.Matches P) :
    ∃u:RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map) ∧
      (∀t∈Icc (0:ℝ) 1,u.map (t:OrientationCircle)=P.path (P.duration*t)) ∧ range u.map=P.support :=by
  let f (t:ℝ):=P.path (P.duration*t)
  have d (t:ℝ):HasDerivAt (fun x:ℝ=>P.duration*x) P.duration t :=by
    have h:=(hasDerivAt_id' t).const_mul P.duration
    simpa only [mul_one] using h
  have reg (t:ℝ) (ht:t∈Icc 0 1):SmoothRegularSurfaceGerm f t:=by
    have inside:P.duration*t∈Icc 0 P.duration:=⟨mul_nonneg P.positive.le ht.1,mul_le_of_le_one_right P.positive.le ht.2⟩
    exact (P.regular _ inside).reparam (g:=fun t=>P.duration*t) (contDiffAt_const.mul contDiffAt_id) (by rw [(d t).deriv];exact P.positive.ne')
  have at0:Tendsto (fun t:ℝ=>P.duration*t) (𝓝 0) (𝓝 0):=by
    simpa only [ContinuousAt,mul_zero] using (continuous_const.mul continuous_id).continuousAt (f:=fun t:ℝ=>P.duration*t) (x:=0)
  have seam:(fun t:ℝ=>f (t+1))=ᶠ[𝓝 0] f:=by
    filter_upwards [m.comp_tendsto at0] with t ht
    exact (congrArg P.path (show P.duration*(t+1)=P.duration+P.duration*t by ring)).trans ht
  obtain ⟨u,sm,ag,_⟩:=regular_surface_curve_of_closed_collar f reg seam
  refine ⟨u,sm,ag,?_⟩
  ext y;constructor
  · rintro ⟨q,rfl⟩
    let t:=AddCircle.equivIco 1 0 q
    have ht:t.val∈Icc (0:ℝ) 1:=⟨t.2.1,by simpa only [zero_add] using t.2.2.le⟩
    refine ⟨P.duration*t.val,⟨mul_nonneg P.positive.le ht.1,mul_le_of_le_one_right P.positive.le ht.2⟩,?_⟩
    exact (ag _ ht).symm.trans (congrArg u.map (AddCircle.coe_equivIco (a:=0) (y:=q)))
  · rintro ⟨x,hx,rfl⟩
    have ht:x/P.duration∈Icc (0:ℝ) 1:=⟨div_nonneg hx.1 P.positive.le,(div_le_one P.positive).mpr hx.2⟩
    refine ⟨((x/P.duration:ℝ):OrientationCircle),(ag _ ht).trans (congrArg P.path ?_)⟩
    field_simp [P.positive.ne']

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem faithful_closed_parameter {P:SpinSmoothSegment Y} (inj:InjOn P.path (Ico 0 P.duration))
    (u:RegularSpinCurve Y) (ag:∀t∈Icc (0:ℝ) 1,u.map (t:OrientationCircle)=P.path (P.duration*t)) :
    Injective u.map :=by
  intro q r eq
  let x:=AddCircle.equivIco 1 0 q
  let y:=AddCircle.equivIco 1 0 r
  have xi:x.val∈Ico (0:ℝ) 1:=by simpa only [zero_add] using x.property
  have yi:y.val∈Ico (0:ℝ) 1:=by simpa only [zero_add] using y.property
  have scale {t:ℝ} (ht:t∈Ico 0 1):P.duration*t∈Ico 0 P.duration:=⟨mul_nonneg P.positive.le ht.1,mul_lt_of_lt_one_right P.positive ht.2⟩
  have ex:=AddCircle.coe_equivIco (a:=0) (y:=q)
  have ey:=AddCircle.coe_equivIco (a:=0) (y:=r)
  have same: P.path (P.duration*x.val)=P.path (P.duration*y.val):=
    (ag x.val ⟨xi.1,xi.2.le⟩).symm.trans ((congrArg u.map ex).trans (eq.trans ((congrArg u.map ey).symm.trans (ag y.val ⟨yi.1,yi.2.le⟩))))
  have tt:=mul_left_cancel₀ P.positive.ne' (inj (scale xi) (scale yi) same)
  exact ex.symm.trans ((congrArg (fun t:ℝ=>(t:OrientationCircle)) tt).trans ey)
end SpinSmoothSegment
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.close
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.faithful_closed_parameter
