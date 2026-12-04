import TwoAxisHelicoid.PaperCrossingTimeIntervals
import TwoAxisHelicoid.PaperJoinedCircleHomology

/-! The actual complete joined circle is parametrized bijectively by the two
retained original arcs and the two open smoothing branches. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem joinedCircle_parameter_equivalence (u v w : C(OrientationCircle,Y)) {W : Set Y}
    (R : SurfaceCrossingResolution (circleRealParameter u) (circleRealParameter v) W)
    (small : R.scale < 1/8) (values : ∀ t∈Icc (0:ℝ) 1,
      w (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) :
    let J := Icc (2*R.scale) (1-2*R.scale)
    let K := Ioo (-1:ℝ) 2
    ∃ e : ((J ⊕ K) ⊕ (J ⊕ K)) ≃ OrientationCircle,
      (∀ t,w (e (Sum.inl (Sum.inl t)))=circleRealParameter u t.val) ∧
      (∀ t,w (e (Sum.inl (Sum.inr t)))=R.first t.val) ∧
      (∀ t,w (e (Sum.inr (Sum.inl t)))=circleRealParameter v t.val) ∧
      ∀ t,w (e (Sum.inr (Sum.inr t)))=R.second t.val := by
  intro J K
  let δ := R.scale
  let A := crossingOutsideDuration δ
  let H := selfCrossingCurveDuration δ 1
  have len : H=A+3 := rfl
  have total : crossingTotalDuration δ=2*H := by change 2*A+6=2*H;linarith
  have sm : 8*δ < 1 := by linarith
  have hp : 0<H := selfCrossingCurveDuration_pos R.scale_pos sm
  have h2 : 0<2*H := by linarith
  obtain ⟨cut,ex,inn⟩ := spin_cut_interval_equiv R.scale_pos sm
  obtain ⟨full,left,right⟩ := spin_circle_two_halves hp
  let e := (Equiv.sumCongr cut cut).trans full
  obtain ⟨p₁,p₂,p₃,p₄⟩ := crossingJoinedTimeline_on_pieces R small
    (circleRealParameter_periodic u) (circleRealParameter_periodic v)
  have val (t : ℝ) (h : t∈Ico (0:ℝ) (2*H)) :
      w ((t/(2*H):ℝ):OrientationCircle)=crossingJoinedTimeline R t := by
    have unit : t/(2*H)∈Icc (0:ℝ) 1 := ⟨div_nonneg h.1 h2.le,(div_le_iff₀ h2).mpr (by simpa using h.2.le)⟩
    have g := values _ unit
    rw [show crossingTotalDuration R.scale=2*H from total,show 2*H*(t/(2*H))=t by field_simp [h2.ne']] at g
    exact g
  have fst (t : J ⊕ K) : w (e (Sum.inl t)) = crossingJoinedTimeline R (cut t).val := by
    change w (full (Sum.inl (cut t))) = _
    rw [left]
    exact val _ ⟨(cut t).property.1,by linarith [(cut t).property.2]⟩
  have snd (t : J ⊕ K) : w (e (Sum.inr t)) = crossingJoinedTimeline R ((cut t).val+H) := by
    change w (full (Sum.inr (cut t))) = _
    rw [right]
    exact val _ ⟨by linarith [(cut t).property.1],by linarith [(cut t).property.2]⟩
  refine ⟨e,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨range,eq⟩ := ex t
    rw [fst,p₁ _ range,eq]
  · intro t
    obtain ⟨range,eq⟩ := inn t
    rw [fst,p₂ _ ⟨range.1.le,range.2.le⟩]
    exact congrArg R.first eq
  · intro t
    obtain ⟨range,eq⟩ := ex t
    change (cut (Sum.inl t)).val∈Icc (0:ℝ) A at range
    rw [snd,p₃ _ ⟨by linarith [range.1],by linarith [range.2]⟩]
    apply congrArg (circleRealParameter v)
    change δ*((cut (Sum.inl t)).val+H-A-1)=t.val
    rw [show (cut (Sum.inl t)).val+H-A-1=(cut (Sum.inl t)).val+2 by linarith]
    exact eq
  · intro t
    obtain ⟨range,eq⟩ := inn t
    change (cut (Sum.inr t)).val∈Ioo A H at range
    rw [snd,p₄ _ ⟨by linarith [range.1],by linarith [range.2]⟩]
    apply congrArg R.second
    change (cut (Sum.inr t)).val+H-2*A-4=t.val
    change (cut (Sum.inr t)).val-A-1=t.val at eq
    linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.joinedCircle_parameter_equivalence
