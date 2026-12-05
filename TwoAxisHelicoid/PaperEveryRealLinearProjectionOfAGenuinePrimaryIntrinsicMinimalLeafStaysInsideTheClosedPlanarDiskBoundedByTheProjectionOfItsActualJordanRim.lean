import TwoAxisHelicoid.PaperAffineLeafHeightMinimum
import TwoAxisHelicoid.PaperTrueMaterialPathsAvoidingTheProjectedCircleCannotEscapeItsEntireOriginalSchoenfliesFilling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The real affine supporting tests are harmonic in the actual intrinsic leaf charts. Their maximum on a true compact Jordan filling is controlled by the actual rim, including constant tests. -/
theorem BlowdownRegularAtlas.every_linear_test_on_a_genuine_intrinsic_leaf_jordan_filling_is_controlled_by_its_actual_rim
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S):
    letI:=A.intrinsicLeafTopology reg
    ∀(F:ℂ→IntrinsicBlowdownLeaf A x),IsOpenEmbedding F→∀(H:E3→L[ℝ]ℝ)(b:ℝ),
      (∀z∈sphere (0:ℂ) 1,H (F z).position≤b)→∀z∈closedBall (0:ℂ) 1,H (F z).position≤b:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_pathConnected reg
  intro F emb H b edge
  let h:=fun q:IntrinsicBlowdownLeaf A x=>H q.position
  have cont:Continuous h:=H.continuous.comp (A.intrinsicLeaf_position_continuous reg)
  have harm(p:IntrinsicBlowdownLeaf A x):HarmonicAt (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p):=by
    let e:=chartAt ℂ p
    have data:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ p)).2
    have sp:=(physical_geometry_of_harmonic_immersion_chart e data (e.map_source (mem_chart_source ℂ p))).1
    have eq:h ∘ e.symm=H ∘ coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm):=by
      funext z
      exact congrArg H (surfaceEuclidean_toCartesian (e.symm z).position).symm
    rw [show chartAt ℂ p=e from rfl,eq]
    exact sp.comp_CLM H
  let K:=F '' closedBall (0:ℂ) 1
  have compact:IsCompact K:=(isCompact_closedBall _ _).image emb.continuous
  by_cases varies:∃p q,h p≠h q
  · have bound(q:IntrinsicBlowdownLeaf A x)(qK:q∈K)(outside:q∉interior K):h q≤b:=by
      obtain ⟨v,vb,rfl⟩:=qK
      have ne:v∉ball (0:ℂ) 1:=by
        intro vin
        exact outside ((interior_maximal (image_mono ball_subset_closedBall) (emb.isOpenMap (ball (0:ℂ) 1) isOpen_ball)) (mem_image_of_mem F vin))
      exact edge _ (mem_sphere_zero_iff_norm.mpr ((mem_closedBall_zero_iff.mp vb).antisymm (le_of_not_gt fun less=>ne (mem_ball_zero_iff.mpr less))))
    intro z hz
    obtain ⟨q,qK,maximal⟩:=compact.exists_isMaxOn ⟨_,mem_image_of_mem F hz⟩ cont.continuousOn
    by_cases qi:q∈interior K
    · let e:=chartAt ℂ q
      have qe:q∈e.source:=mem_chart_source ℂ q
      have back:Tendsto e.symm (𝓝 (e q)) (𝓝 q):=by simpa only [e.left_inv qe] using (e.symm.continuousAt (e.map_source qe)).tendsto
      have mx:IsLocalMax (h ∘ e.symm) (e q):=by
        change ∀ᶠ z in 𝓝 (e q),h (e.symm z)≤h (e.symm (e q))
        rw [e.left_inv qe]
        filter_upwards [back.eventually (mem_interior_iff_mem_nhds.mp qi)] with z hK using maximal hK
      have plateau:=harmonic_eventually_constant_at_local_max (harm q) mx
      have neighborhood:h=ᶠ[𝓝 q] fun _=>h q:=by
        filter_upwards [e.open_source.mem_nhds qe,(e.continuousAt qe).eventually plateau] with p hp eh
        change h (e.symm (e p))=h (e.symm (e q)) at eh
        simpa only [e.left_inv hp,e.left_inv qe] using eh
      have zero:(fun p=>h p-h q)=ᶠ[𝓝 q] 0:=neighborhood.mono fun _ eq=>sub_eq_zero.mpr eq
      have fixed:=analytic_equation_continues_in_local_charts (f:=fun p=>h p-h q)
        (fun p=>⟨chartAt ℂ p,mem_chart_source ℂ p,(_root_.HarmonicAt.analyticAt (harm p)).sub analyticAt_const⟩) zero
      obtain ⟨i,j,diff⟩:=varies
      exact (diff ((sub_eq_zero.mp (fixed i)).trans (sub_eq_zero.mp (fixed j)).symm)).elim
    · exact (maximal (mem_image_of_mem F hz)).trans (bound q qK qi)
  · intro z _
    have same:h (F z)=h (F 1):=by by_contra neq;exact varies ⟨_,_,neq⟩
    exact same.trans_le (edge 1 (by simp))
/-- The projected convex hull bound uses a supporting real-linear functional chosen from the projected point itself. No projection immersion condition is imposed away from the boundary. -/
theorem BlowdownRegularAtlas.the_projection_of_every_genuine_intrinsic_leaf_jordan_filling_lies_in_each_closed_disk_that_contains_its_rim
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S):
    letI:=A.intrinsicLeafTopology reg
    ∀(F:ℂ→IntrinsicBlowdownLeaf A x),IsOpenEmbedding F→∀(P:E3→L[ℝ]ℂ)(c:ℂ)(R:ℝ),
      (∀z∈sphere (0:ℂ) 1,P (F z).position∈closedBall c R)→∀z∈closedBall (0:ℂ) 1,P (F z).position∈closedBall c R:=by
  let _:=A.intrinsicLeafTopology reg
  intro F emb P c R edge z zb
  let u:=P (F z).position-c
  let H: E3→L[ℝ]ℝ:=(innerSL ℝ u).comp P
  have edgeTest(t:ℂ)(ht:t∈sphere (0:ℂ) 1):H (F t).position≤‖u‖*R+inner ℝ u c:=by
    have e:=edge t ht
    have B:‖P (F t).position-c‖≤R:=by simpa only [mem_closedBall,dist_eq_norm] using e
    have tr:=real_inner_le_norm u (P (F t).position-c)
    rw [inner_sub_right] at tr
    change inner ℝ u (P (F t).position)≤_
    linarith only [tr,mul_le_mul_of_nonneg_left B (norm_nonneg u)]
  have out:=A.every_linear_test_on_a_genuine_intrinsic_leaf_jordan_filling_is_controlled_by_its_actual_rim reg F emb H _ edgeTest z zb
  change inner ℝ u (P (F z).position)≤‖u‖*R+inner ℝ u c at out
  have sq:‖u‖^2≤‖u‖*R:=by
    rw [←real_inner_self_eq_norm_sq,show inner ℝ u u=inner ℝ u (P (F z).position)-inner ℝ u c from inner_sub_right ..]
    linarith only [out]
  have Rpos:0≤R:=dist_nonneg.trans (mem_closedBall.mp (edge 1 (by simp)))
  change dist _ c≤R
  rw [dist_eq_norm]
  change ‖u‖≤R
  by_contra! larger
  exact (mul_lt_mul_of_pos_left larger (Rpos.trans_lt larger)).not_ge (by simpa only [pow_two] using sq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.every_linear_test_on_a_genuine_intrinsic_leaf_jordan_filling_is_controlled_by_its_actual_rim
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.the_projection_of_every_genuine_intrinsic_leaf_jordan_filling_lies_in_each_closed_disk_that_contains_its_rim
