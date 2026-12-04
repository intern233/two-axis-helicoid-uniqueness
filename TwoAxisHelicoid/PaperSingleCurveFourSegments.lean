import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses

noncomputable section
namespace TwoAxisHelicoid.Paper.SpinSmoothSegment
open Set Filter Topology Function
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem visit_left (P Q : SpinSmoothSegment Y) (m:P.Matches Q) {t:ℝ} (ht:t≤P.duration) :
    (P.join Q m).path t=P.path t := (P.concat_germ_left Q m ht).eq_of_nhds

theorem visit_right (P Q : SpinSmoothSegment Y) (m:P.Matches Q) {t:ℝ} (ht:0≤t) :
    (P.join Q m).path (P.duration+t)=Q.path t :=by
  have eq:=(P.concat_germ_right Q m (show P.duration≤P.duration+t by linarith)).eq_of_nhds
  change P.concatPath Q (P.duration+t)=Q.path t
  simpa only [add_sub_cancel_left] using eq

/-- Travel cyclically through four smooth segments. Every point of every
closed time interval has the stated parameter of one regular closed curve. -/
theorem close_four_visits (P J Q K:SpinSmoothSegment Y)
    (m₁:P.Matches J) (m₂:J.Matches Q) (m₃:Q.Matches K) (m₄:K.Matches P) :
    let A:=P.duration
    let B:=A+J.duration
    let C:=B+Q.duration
    let T:=C+K.duration
    ∃w:RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀t∈Icc 0 P.duration,w.map ((t/T:ℝ):OrientationCircle)=P.path t) ∧
      (∀t∈Icc 0 J.duration,w.map (((A+t)/T:ℝ):OrientationCircle)=J.path t) ∧
      (∀t∈Icc 0 Q.duration,w.map (((B+t)/T:ℝ):OrientationCircle)=Q.path t) ∧
      (∀t∈Icc 0 K.duration,w.map (((C+t)/T:ℝ):OrientationCircle)=K.path t) :=by
  intro A B C T
  let V:=P.join J m₁
  let jv:=matches_after_join m₁ m₂
  let W:=V.join Q jv
  let jh:=matches_after_join jv m₃
  let H:=W.join K jh
  have kv:K.Matches V:=matches_before_join m₄ m₁
  have kw:K.Matches W:=matches_before_join kv jv
  have kh:K.Matches H:=matches_before_join kw jh
  obtain ⟨w,sw,travel,_⟩:=close H (matches_after_join jh kh)
  have va:V.duration=B:=rfl
  have wa:W.duration=C:=rfl
  have ha:H.duration=T:=rfl
  have tp:0<T:=H.positive
  have eval {t:ℝ} (nt:0≤t) (lt:t≤T):w.map ((t/T:ℝ):OrientationCircle)=H.path t:=by
    have z:=travel (t/T) ⟨div_nonneg nt tp.le,(div_le_one tp).mpr lt⟩
    rwa [ha,show T*(t/T)=t by field_simp] at z
  have sizes : 0<A ∧ A<B ∧ B<C ∧ C<T:=by dsimp [A,B,C,T];exact ⟨P.positive,by linarith [J.positive],by linarith [Q.positive],by linarith [K.positive]⟩
  obtain ⟨a,b,c,d⟩:=sizes
  refine ⟨w,sw,?_,?_,?_,?_⟩
  · intro t ht
    have lim:t≤A:=ht.2
    rw [eval ht.1 (by linarith)]
    exact (visit_left W K jh (by rw [wa];linarith)).trans
      ((visit_left V Q jv (by rw [va];linarith)).trans (visit_left P J m₁ ht.2))
  · intro t ht
    have lim:A+t≤B:=add_le_add_right ht.2 A
    rw [eval (by linarith [ht.1]) (by linarith)]
    exact (visit_left W K jh (by rw [wa];linarith)).trans
      ((visit_left V Q jv (va ▸ lim)).trans (visit_right P J m₁ ht.1))
  · intro t ht
    have lim:B+t≤C:=add_le_add_right ht.2 B
    rw [eval (by linarith [ht.1]) (by linarith)]
    exact (visit_left W K jh (wa ▸ lim)).trans (visit_right V Q jv ht.1)
  · intro t ht
    have lim:C+t≤T:=add_le_add_right ht.2 C
    rw [eval (by linarith [ht.1]) lim]
    exact visit_right W K jh ht.1
end TwoAxisHelicoid.Paper.SpinSmoothSegment
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.close_four_visits
