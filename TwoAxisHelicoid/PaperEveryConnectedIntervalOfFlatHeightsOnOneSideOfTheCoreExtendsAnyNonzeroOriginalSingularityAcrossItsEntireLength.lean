import TwoAxisHelicoid.PaperEachSufficientlyCloseFullFlatHeightForcesANearbyActualSingularityAtMostALinearDistanceAway
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- On every interval of full flat levels on one side of height zero,
a genuine nonzero singularity continues all the way to the other end.
The interval may start or end at zero. Both height orientations are
allowed, and the Euclidean travel bound is linear in its whole length. -/
theorem a_nonzero_genuine_singularity_continues_through_every_interval_of_full_flat_heights_that_does_not_cross_the_collapsed_core_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃C:ℝ,1≤C ∧ ∀(n:E3)(p:E3),p∈S → p≠0 → ∀H:ℝ,inner ℝ p n≤H →
      (0≤ inner ℝ p n ∨ H≤0) →
      (∀t∈Icc (inner ℝ p n) H,IsFlatBlowdownPlane A n t) →
      ∃q∈S,inner ℝ q n=H ∧ dist q p≤C*(H-inner ℝ p n) := by
  obtain ⟨C,cp,reach⟩:=every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one
    s finer sh A blow regular hits outside
  have pos:0<C:=zero_lt_one.trans_le cp
  refine ⟨C,cp,?_⟩
  intro n p sp pn H order side levels
  let h:=fun x:E3=>inner ℝ x n
  have hc:Continuous h:=continuous_id.inner continuous_const
  let K:=S∩{w|h w≤H}∩{w|dist w p≤C*(h w-h p)}
  have ck:IsClosed K:=(A.closedS.inter (isClosed_le hc continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) (continuous_const.mul (hc.sub continuous_const)))
  have bounded:K⊆closedBall p (C*(H-h p)):=by
    intro w hw
    exact mem_closedBall.mpr (hw.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hw.1.2 _) pos.le))
  have compact:IsCompact K:=(isCompact_closedBall p _).of_isClosed_subset ck bounded
  have pk:p∈K:=⟨⟨sp,order⟩,by simp⟩
  obtain ⟨q,hq,largest⟩:=compact.exists_isMaxOn ⟨p,pk⟩ hc.continuousOn
  by_cases eq:h q=H
  · exact ⟨q,hq.1.1,eq,eq ▸ hq.2⟩
  have room:h q<H:=lt_of_le_of_ne hq.1.2 eq
  have nonzero:q≠0:=by
    rintro rfl
    have zero:h 0=0:=inner_zero_left _
    rcases side with pp|HH
    · have nonpos:h p≤0:=zero ▸ largest pk
      have eqp:h p=0:=le_antisymm nonpos pp
      have raw:dist 0 p≤C*(h 0-h p):=hq.2
      have dist0:dist 0 p≤0:=by simpa only [zero,eqp,sub_self,mul_zero] using raw
      exact pn (dist_eq_zero.mp (le_antisymm dist0 dist_nonneg)).symm
    · rw [zero] at room
      exact room.not_ge HH
  let e:=min ((H-h q)/2) (‖q‖/(2*C))
  have ep:0<e:=lt_min (half_pos (sub_pos.mpr room)) (div_pos (norm_pos_iff.mpr nonzero) (by positivity))
  let t:=h q+e
  have above:h q<t:=by dsimp [t];linarith
  have below:t≤H:=by dsimp [t];linarith only [min_le_left ((H-h q)/2) (‖q‖/(2*C)),room]
  have near:C*|t-inner ℝ q n|<‖q‖:=by
    change C*|h q+e-h q|<‖q‖
    rw [add_sub_cancel_left,abs_of_pos ep]
    have ee:e*(2*C)≤‖q‖:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [ee,mul_pos ep pos]
  obtain ⟨w,sw,wh,wd⟩:=reach (levels t ⟨(largest pk).trans above.le,below⟩) q hq.1.1 nonzero near
  have wt:h w=t:=wh
  have dif:|t-inner ℝ q n|=e:=by change |h q+e-h q|=e;rw [add_sub_cancel_left,abs_of_pos ep]
  have wk:w∈K:=by
    refine ⟨⟨sw,show h w≤H from wt.symm ▸ below⟩,?_⟩
    calc
      dist w p≤dist w q+dist q p:=dist_triangle _ _ _
      _≤C*e+C*(h q-h p):=add_le_add (dif ▸ wd) hq.2
      _=C*(h w-h p):=by rw [wt];dsimp only [t];ring
  have high:h w≤h q:=largest wk
  rw [wt] at high
  exact (above.not_ge high).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_genuine_singularity_continues_through_every_interval_of_full_flat_heights_that_does_not_cross_the_collapsed_core_height
