import TwoAxisHelicoid.PaperPositiveSheetsOfEveryActualPrimaryGapLeafAdmitUniformExactHorizontalGraphDisksWithTwoSidedMultiplicativeHeightControlAtAllRegularPointsOfTheCentralFlatFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A finite conjugate value at a regular bottom point can be transported to every nearby exact vertical fiber. The resulting samples land on the specified physical leaf and converge to exactly the original conjugate label. -/
theorem uniform_projection_charts_with_conjugate_error_controlled_by_affine_height_excess_propagate_joint_contacts_to_neighboring_exact_fibers
    {n:E3}(un:‖n‖=1)(Λ:Set E3)(φ:E3→ℝ)(c:ℝ){w:E3}{v η ρ δ:ℝ}(ep:0<η)(dp:0<δ)
    (joint:(w,v)∈closure ((fun y:E3=>(y,φ y)) '' Λ)):
    let P:=concentrationPlaneProjection un
    let H:=fun z:E3=>inner ℝ n z-c
    H w=0 → (∀y∈Λ,0<H y) →
    (∀y∈Λ,dist y w<η→0<H y→H y<δ→∀u∈ball (P y) ρ,
      ∃p∈Λ,P p=u ∧ H p≤2*H y ∧ |φ p-φ y|≤H y/4)→
    ∀w':E3,H w'=0→dist (P w') (P w)<ρ→∃q:ℕ→E3,
      (∀i,q i∈Λ ∧ P (q i)=P w') ∧ Tendsto q atTop (𝓝 w') ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  intro P H floor hp charts w' bottom close
  obtain ⟨e,inside,conv⟩:=mem_closure_iff_seq_limit.mp joint
  choose p pl pe using inside
  have joint':Tendsto (fun i=>(p i,φ (p i))) atTop (𝓝 (w,v)):=conv.congr (fun i=>(pe i).symm)
  have pc:Tendsto p atTop (𝓝 w):=continuous_fst.continuousAt.tendsto.comp joint'
  have fc:Tendsto (φ ∘ p) atTop (𝓝 v):=continuous_snd.continuousAt.tendsto.comp joint'
  have hcont:Continuous H:=(innerSL ℝ n).continuous.sub continuous_const
  have hc:Tendsto (H ∘ p) atTop (𝓝 0):=floor ▸ hcont.continuousAt.tendsto.comp pc
  have ppc:Tendsto (P ∘ p) atTop (𝓝 (P w)):=P.continuous.continuousAt.tendsto.comp pc
  have near:∀ᶠ i in atTop,dist (P w') (P (p i))<ρ:=((tendsto_const_nhds (x:=P w')).dist ppc).eventually_lt_const close
  have ev:∀ᶠ i in atTop, ∃q∈Λ,P q=P w' ∧ H q≤2*H (p i) ∧ |φ q-φ (p i)|≤H (p i)/4:=by
    filter_upwards [near,pc (ball_mem_nhds w ep),hc (Iio_mem_nhds dp)] with i ni wi hi
    exact charts _ (pl i) wi (hp _ (pl i)) hi _ ni
  obtain ⟨N,eN⟩:=eventually_atTop.mp ev
  let k(i:ℕ):=N+i
  have inc:StrictMono k:=fun _ _ vi=>Nat.add_lt_add_left vi N
  choose q qm qp qh qf using fun i=>eN (k i) (Nat.le_add_right _ _)
  have hk:Tendsto (fun i=>H (p (k i))) atTop (𝓝 0):=hc.comp inc.tendsto_atTop
  have q0:Tendsto (fun i=>H (q i)) atTop (𝓝 0):=squeeze_zero (fun i=>(hp _ (qm i)).le) qh (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul hk)
  have qc:Tendsto q atTop (𝓝 w'):=tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun i=>dist_nonneg) (fun i=>by
    have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (q i) w'
    have ex:inner ℝ n (q i)-inner ℝ n w'=H (q i)-H w':=by dsimp only [H];ring
    rw [ex] at line
    change dist (q i) w'≤dist (P (q i)) (P w')+|H (q i)-H w'| at line
    simpa only [qp i,dist_self,zero_add,bottom,sub_zero,abs_of_pos (hp _ (qm i))] using line) q0)
  have sub:Tendsto (fun i=>φ (q i)-φ (p (k i))) atTop (𝓝 0):=squeeze_zero_norm (fun i=>qf i) (by simpa using hk.div_const 4)
  have sum:=sub.add (fc.comp inc.tendsto_atTop)
  refine ⟨q,fun i=>⟨qm i,qp i⟩,qc,?_⟩
  change Tendsto (fun i=>φ (q i)) atTop (𝓝 v)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using sum
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_projection_charts_with_conjugate_error_controlled_by_affine_height_excess_propagate_joint_contacts_to_neighboring_exact_fibers
