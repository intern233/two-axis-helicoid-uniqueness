import TwoAxisHelicoid.PaperAllGenuineBlowdownSingularitiesOfAnArbitraryPuncturedTorusHaveOneCommonHeightWithSinglePointNonzeroFibers
import TwoAxisHelicoid.PaperEveryNonzeroOriginalBlowdownSingularityOnATrueFlatLeafHasAnActualDoubleConeForTheEntireSingularSet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem cone_upper_endpoint {S:Set E3}(closed:IsClosed S)
    {h:E3→ℝ}(ch:Continuous h){B:ℝ}(bp:0<B)
    (cone:∀q∈S,q≠0 → ∃r>0,∀w∈S,dist w q<r → dist w q≤B*|h w-h q|)
    {p:E3}(sp:p∈S){H:ℝ}(above:h p≤H):
    ∃q∈S,h p≤h q ∧ h q≤H ∧ dist q p≤B*(h q-h p) ∧
      (h q=H ∨ q=0 ∨ ∃r>0,∀w∈S,dist w q<r → h w≤h q) := by
  let K:Set E3:=S∩{w|h w≤H}∩{w|dist w p≤B*(h w-h p)}
  have ck:IsClosed K:=(closed.inter (isClosed_le ch continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) (continuous_const.mul (ch.sub continuous_const)))
  have bounded:K⊆closedBall p (B*(H-h p)):=by
    intro w hw
    exact mem_closedBall.mpr (hw.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hw.1.2 _) bp.le))
  have compact:IsCompact K:=(isCompact_closedBall p _).of_isClosed_subset ck bounded
  have pk:p∈K:=⟨⟨sp,above⟩,by simp⟩
  obtain ⟨q,hq,largest⟩:=compact.exists_isMaxOn ⟨p,pk⟩ ch.continuousOn
  refine ⟨q,hq.1.1,largest pk,hq.1.2,hq.2,?_⟩
  by_cases eq:h q=H
  · exact Or.inl eq
  by_cases zero:q=0
  · exact Or.inr (Or.inl zero)
  right;right
  obtain ⟨r,rp,slope⟩:=cone q hq.1.1 zero
  have inside:{w|h w<H}∈𝓝 q:=ch.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_of_le_of_ne hq.1.2 eq))
  obtain ⟨d,dp,within⟩:=Metric.mem_nhds_iff.mp inside
  refine ⟨min r d,lt_min rp dp,?_⟩
  intro w sw close
  by_contra! higher
  have wh:h w<H:=within (mem_ball.mpr (close.trans_le (min_le_right _ _)))
  have diff:=slope w sw (close.trans_le (min_le_left _ _))
  rw [abs_of_nonneg (sub_nonneg.mpr higher.le)] at diff
  have reach:dist w p≤B*(h w-h p):=calc
    dist w p≤dist w q+dist q p:=dist_triangle _ _ _
    _≤B*(h w-h q)+B*(h q-h p):=add_le_add diff hq.2
    _=B*(h w-h p):=by ring
  exact higher.not_ge (largest (show w∈K from ⟨⟨sw,wh.le⟩,reach⟩))

/-- Starting at any singular point and moving toward an arbitrary height,
the closed forward cone contains either that target height, the origin,
or a genuine one-sided singular endpoint. The distance bound controls
escape in the two horizontal directions without assuming connectedness. -/
theorem any_prescribed_signed_height_in_an_arbitrary_original_blowdown_is_reached_or_blocked_by_a_true_one_sided_singularity_at_controlled_distance
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃(n:E3)(B:ℝ),‖n‖=1 ∧ 0<B ∧
      (∀c:ℝ,c≠0 → (S∩{q:E3|inner ℝ q n=c}).Subsingleton) ∧
      (∀z∈S,z≠0 → IsFlatBlowdownPlane A n (inner ℝ z n)) ∧
      ∀σ:ℝ,σ=1 ∨ σ= -1 → ∀p∈S,∀H:ℝ,σ*inner ℝ p n≤H →
        ∃q∈S,σ*inner ℝ p n≤σ*inner ℝ q n ∧ σ*inner ℝ q n≤H ∧
          dist q p≤B*(σ*inner ℝ q n-σ*inner ℝ p n) ∧
          (σ*inner ℝ q n=H ∨ q=0 ∨
            ∃r>0,∀w∈S,dist w q<r → σ*inner ℝ w n≤σ*inner ℝ q n) := by
  obtain ⟨n,nu,fib,_,flat⟩:=all_genuine_singularities_of_an_arbitrary_one_ended_original_torus_have_a_common_height_with_single_point_noncentral_fibers
    s finer sh A blow regular hits outside
  obtain ⟨γ,gp,loc⟩:=near_every_nonzero_raw_singularity_on_a_true_flat_blowdown_level_the_entire_singular_set_obeys_a_fixed_double_cone
  let B:=γ⁻¹
  have bp:0<B:=inv_pos.mpr gp
  refine ⟨n,B,nu,bp,fib,flat,?_⟩
  intro σ sign p sp H above
  let h:=fun w:E3=>σ*inner ℝ w n
  have cc:Continuous h:=continuous_const.mul (continuous_id.inner continuous_const)
  apply cone_upper_endpoint A.closedS cc bp _ sp above
  intro q sq nz
  obtain ⟨r,rp,ctl⟩:=loc s finer A blow regular hits outside sh nz sq rfl (flat q sq nz)
  refine ⟨r,rp,?_⟩
  intro w sw close
  have absEq:|h w-h q|=|inner ℝ (w-q) n|:=by
    dsimp [h]
    rw [←mul_sub,abs_mul,inner_sub_left]
    rcases sign with rfl|rfl <;> simp
  rcases ctl w sw close with rfl|angle
  · simp
  rw [absEq]
  change dist w q≤γ⁻¹*|inner ℝ (w-q) n|
  rw [←div_eq_inv_mul]
  exact (le_div_iff₀ gp).mpr (by simpa only [mul_comm] using angle.le)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_prescribed_signed_height_in_an_arbitrary_original_blowdown_is_reached_or_blocked_by_a_true_one_sided_singularity_at_controlled_distance
