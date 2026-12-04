import TwoAxisHelicoid.PaperSpinSaddleSwitchCollars
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinSmoothSegment (Y:Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  duration:ℝ
  positive:0<duration
  path:ℝ→Y
  regular:∀t∈Icc 0 duration,SmoothRegularSurfaceGerm path t

namespace SpinSmoothSegment
def Matches (P Q:SpinSmoothSegment Y):Prop := (fun t=>P.path (P.duration+t))=ᶠ[𝓝 0] Q.path

def support (P:SpinSmoothSegment Y):Set Y:=P.path '' Icc 0 P.duration

def interiorTrace (P:SpinSmoothSegment Y):Set Y:=P.path '' Ioo 0 P.duration

def concatPath (P Q:SpinSmoothSegment Y) (t:ℝ):Y:= if t<P.duration then P.path t else Q.path (t-P.duration)

theorem concat_germ_left (P Q:SpinSmoothSegment Y) (m:P.Matches Q) {t:ℝ} (ht:t≤P.duration) :
    P.concatPath Q=ᶠ[𝓝 t] P.path :=by
  rcases ht.eq_or_lt with rfl|lt
  · have at0:Tendsto (fun x:ℝ=>x-P.duration) (𝓝 P.duration) (𝓝 0):=by
      simpa only [ContinuousAt,sub_self] using (continuous_id.sub continuous_const).continuousAt (f:=fun x:ℝ=>x-P.duration) (x:=P.duration)
    filter_upwards [m.comp_tendsto at0] with x hx
    change P.path (P.duration+(x-P.duration))=Q.path (x-P.duration) at hx
    rw [show P.duration+(x-P.duration)=x by ring] at hx
    by_cases z:x<P.duration <;> simp [concatPath,z,hx]
  · filter_upwards [gt_mem_nhds lt] with x hx
    simp [concatPath,hx]

theorem concat_germ_right (P Q:SpinSmoothSegment Y) (m:P.Matches Q) {t:ℝ} (ht:P.duration≤t) :
    P.concatPath Q=ᶠ[𝓝 t] (fun x=>Q.path (x-P.duration)) :=by
  rcases ht.eq_or_lt with eq|lt
  · subst t
    have at0:Tendsto (fun x:ℝ=>x-P.duration) (𝓝 P.duration) (𝓝 0):=by
      simpa only [ContinuousAt,sub_self] using (continuous_id.sub continuous_const).continuousAt (f:=fun x:ℝ=>x-P.duration) (x:=P.duration)
    apply (P.concat_germ_left Q m le_rfl).trans
    filter_upwards [m.comp_tendsto at0] with x hx
    change P.path (P.duration+(x-P.duration))=Q.path (x-P.duration) at hx
    rwa [show P.duration+(x-P.duration)=x by ring] at hx
  · filter_upwards [lt_mem_nhds lt] with x hx
    simp [concatPath,not_lt.mpr hx.le]

variable [IsManifold 𝓘(ℂ) ω Y]
def join (P Q:SpinSmoothSegment Y) (m:P.Matches Q):SpinSmoothSegment Y := by
  refine ⟨P.duration+Q.duration,add_pos P.positive Q.positive,P.concatPath Q,?_⟩
  intro t ht
  by_cases before:t≤P.duration
  · exact (P.regular t ⟨ht.1,before⟩).congr (P.concat_germ_left Q m before)
  · have after:P.duration≤t:=(lt_of_not_ge before).le
    have hg:SmoothRegularSurfaceGerm Q.path (t-P.duration):=Q.regular _ ⟨sub_nonneg.mpr after,by linarith [ht.2]⟩
    have d:deriv (fun x:ℝ=>x-P.duration) t=1:=((hasDerivAt_id t).sub_const P.duration).deriv
    apply (hg.reparam (g:=fun x:ℝ=>x-P.duration) (contDiffAt_id.sub contDiffAt_const) (d ▸ one_ne_zero)).congr
    exact P.concat_germ_right Q m after

theorem join_support (P Q:SpinSmoothSegment Y) (m:P.Matches Q):
    (P.join Q m).support=P.support∪Q.support :=by
  ext y;constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases le:t≤P.duration
    · exact Or.inl ⟨t,⟨ht.1,le⟩,(P.concat_germ_left Q m le).self_of_nhds.symm⟩
    · exact Or.inr ⟨t-P.duration,⟨by linarith,by have up:t≤P.duration+Q.duration:=ht.2;linarith⟩,(P.concat_germ_right Q m (lt_of_not_ge le).le).self_of_nhds.symm⟩
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact ⟨t,⟨ht.1,by change t≤P.duration+Q.duration;linarith [ht.2,Q.positive]⟩,(P.concat_germ_left Q m ht.2).self_of_nhds⟩
    · refine ⟨P.duration+t,⟨by linarith [ht.1,P.positive],by change P.duration+t≤P.duration+Q.duration;linarith [ht.2]⟩,?_⟩
      exact (P.concat_germ_right Q m (show P.duration≤P.duration+t by linarith [ht.1])).self_of_nhds.trans (congrArg Q.path (by ring))
end SpinSmoothSegment
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.join_support
