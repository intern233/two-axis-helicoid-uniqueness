import TwoAxisHelicoid.PaperOriginalSingularDiskComponent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- The original two coordinate lines form a closed spatial set. -/
theorem original_horizontal_vertical_union_closed : IsClosed (x1Axis∪x3Axis):=by
  have hx1_cl : IsClosed x1Axis := by
    have : x1Axis = {z : E3 | z 1 = 0 ∧ z 2 = 0} := by
      ext z; constructor
      · rintro ⟨t, rfl⟩; simp
      · rintro ⟨h1, h2⟩; exact ⟨z 0, by apply PiLp.ext; intro j; fin_cases j <;> simp [h1, h2]⟩
    rw [this]
    exact (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const).inter
      (isClosed_eq ((continuous_apply 2).comp surfaceCartesianEquiv.continuous) continuous_const)
  have hx3_cl : IsClosed x3Axis := by
    have : x3Axis = {z : E3 | z 0 = 0 ∧ z 1 = 0} := by
      ext z; constructor
      · rintro ⟨t, rfl⟩; simp
      · rintro ⟨h0, h1⟩; exact ⟨z 2, by apply PiLp.ext; intro j; fin_cases j <;> simp [h0, h1]⟩
    rw [this]
    exact (isClosed_eq ((continuous_apply 0).comp surfaceCartesianEquiv.continuous) continuous_const).inter
      (isClosed_eq ((continuous_apply 1).comp surfaceCartesianEquiv.continuous) continuous_const)
  exact hx1_cl.union hx3_cl

/-- All original samples in a neighborhood of an off-axis singular
point lie, on the given ultrafilter, in just one of the two fundamental
components of the complement of the straight lines. -/
theorem raw_off_axis_singular_has_single_original_side
    (s:PaperSurface) {a:ℕ→ℝ} (pos:∀n,0<a n) (shrinks:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    (u v:s.carrier)
    (cover:s.axisComplement=connectedComponentIn s.axisComplement u∪connectedComponentIn s.axisComplement v)
    (z:E3)(off:z∉x1Axis∪x3Axis)
    (singular:∀V∈𝓝 z,∀K:ℝ,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V ∧
        K < surfaceCurvatureScale (fun t=>a n • s.position t) p):
    ∃r:ℝ,0<r ∧ ∃w:s.carrier,(w=u ∨ w=v) ∧
      ∀ᶠ n in (l:Filter ℕ),∀p:s.carrier,a n • coordinateToEuclidean (s.position p)∈ball z r →
        p∈connectedComponentIn s.axisComplement w:=by
  have zn:z≠0:=by
    rintro rfl
    exact off (Or.inl ⟨0,by apply PiLp.ext;intro i;fin_cases i <;> rfl⟩)
  obtain ⟨δ,dp,sub⟩:=Metric.isOpen_iff.mp original_horizontal_vertical_union_closed.isOpen_compl z off
  let R:=min δ (‖z‖/2)
  have rp:0<R:=lt_min dp (div_pos (norm_pos_iff.mpr zn) (by norm_num))
  obtain ⟨ε,ep,es,disk⟩:=raw_singular_samples_in_one_original_disk
  let X(n:ℕ)(p:s.carrier):=a n • coordinateToEuclidean (s.position p)
  let same(n:ℕ)(w:s.carrier):Prop:=∀p:s.carrier,X n p∈ball z (ε*R)→p∈connectedComponentIn s.axisComplement w
  have choice:∀ᶠ n in (l:Filter ℕ),same n u ∨ same n v:=by
    filter_upwards [finer (disk s pos shrinks z zn singular R rp (min_le_right _ _))] with n data
    obtain ⟨t,ts,p,_,pl,inside⟩:=data
    have eq:coordinateToEuclidean ∘ (fun q=>a n • s.position q)=X n:=by funext q;exact map_smul _ _ _
    rw [eq] at pl inside
    have safe:(X n) ⁻¹' ball z t⊆s.axisComplement:=by
      intro w loc
      have offAxes:X n w∉x1Axis∪x3Axis:=sub (ball_subset_ball (ts.2.le.trans (min_le_left _ _)) loc)
      constructor
      · intro hx
        exact offAxes (Or.inl ⟨a n*s.position w 0,by apply PiLp.ext;intro j;fin_cases j <;> simp [X,coordinateToEuclidean,hx.1,hx.2]⟩)
      · intro hx
        exact offAxes (Or.inr ⟨a n*s.position w 2,by apply PiLp.ext;intro j;fin_cases j <;> simp [X,coordinateToEuclidean,hx.1,hx.2]⟩)
    have qsmall:ε*R<t:=by nlinarith [ts.1,mul_le_mul_of_nonneg_right es rp.le]
    have ip:p∈s.axisComplement:=safe (ball_subset_ball qsmall.le pl)
    rw [cover] at ip
    have transfer(w:s.carrier)(pw:p∈connectedComponentIn s.axisComplement w):same n w:=by
      intro q loc
      have inc:=connectedComponentIn_mono p safe (inside q loc)
      rwa [←connectedComponentIn_eq pw] at inc
    exact ip.elim (fun h=>Or.inl (transfer _ h)) (fun h=>Or.inr (transfer _ h))
  refine ⟨ε*R,mul_pos ep rp,?_⟩
  rcases l.eventually_or.mp choice with hu|hv
  · exact ⟨u,Or.inl rfl,hu⟩
  · exact ⟨v,Or.inr rfl,hv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_off_axis_singular_has_single_original_side
