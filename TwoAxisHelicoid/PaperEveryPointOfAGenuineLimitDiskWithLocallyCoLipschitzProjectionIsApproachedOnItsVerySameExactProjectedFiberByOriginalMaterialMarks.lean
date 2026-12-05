import TwoAxisHelicoid.PaperAUniformlyCoLipschitzProjectionOfOneGenuineNonflatCenteredDiskGivesTrueOriginalSectionsThroughItsOwnCentersSimultaneouslyConfinedToAnyOpenSetContainingItsCompactDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Projection-exact sample sequences on the original index set can be
selected at the center of a genuine disk with a lower projected chord.
The selected physical values tend to the specified spatial point. -/
theorem CenteredOriginalLimitDisk.every_center_with_a_projected_lower_chord_has_an_original_mark_sequence_converging_to_it_on_its_exact_projected_fiber
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (bp:∀i,0<b i){n:E3}(un:‖n‖=1){d m:ℝ}(dp : 0 < d)(sm : d < Q.radius)(mp : 0 < m):
    let Z:=fun i u=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) u)
    let F:=fun u=>coordinateToEuclidean (Q.position u)
    let P:=concentrationPlaneProjection un
    (∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,m*dist u v≤dist (P (F u)) (P (F v))) →
    ∃p:ℕ→s.carrier,Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 (F 0)) ∧ (∀ᶠ i in (l:Filter ℕ),P (Z i (p i))=P (F 0)) := by
  classical
  intro Z F P chords
  have zR:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have lim:Tendsto (fun i=>P (Z i (Q.parameter i 0))) (l:Filter ℕ) (𝓝 (P (F 0))):=(P.continuous.comp coordinateToEuclidean.continuous).continuousAt.tendsto.comp (Q.values.tendsto_at zR)
  have fct:ContinuousAt F 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 zR).continuousAt
  have has(ε:ℝ)(ep:0<ε):∀ᶠ i in (l:Filter ℕ),∃p:s.carrier,P (Z i p)=P (F 0) ∧ dist (Z i p) (F 0)<ε:=by
    obtain ⟨r,rp,inB⟩:=Metric.mem_nhds_iff.mp (fct (ball_mem_nhds (F 0) ep))
    let h:=min r d/2
    have hp:0<h:=half_pos (lt_min rp dp)
    have hr:h<r:=(half_lt_self (lt_min rp dp)).trans_le (min_le_left _ _)
    have hd:h≤d:=(half_le_self (lt_min rp dp).le).trans (min_le_right _ _)
    have inv:=Q.one_true_disk_with_a_lower_projected_chord_bound_supplies_original_sections_in_every_open_spatial_neighborhood_of_its_closed_subdisk bp un hp (hd.trans_lt sm) mp (ball (F 0) ε) isOpen_ball
      (fun u hu=>inB (closedBall_subset_ball hr hu)) (fun u hu v hv=>chords u (closedBall_subset_closedBall hd hu) v (closedBall_subset_closedBall hd hv))
    have size:0 < m/2*h:=mul_pos (half_pos mp) hp
    filter_upwards [inv,Metric.tendsto_nhds.mp lim (m/2*h) size] with i ⟨g,_,_,law⟩ close
    exact ⟨g (P (F 0)),law _ (mem_ball.mpr ((dist_comm _ _).trans_lt close))⟩
  let K:=fun i=>range (Z i) ∩ P ⁻¹' {P (F 0)}
  have closed(i:ℕ):IsClosed (K i):=((surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i))).isClosed_range).inter (isClosed_singleton.preimage P.continuous)
  let ok:=fun i (p:s.carrier)=>P (Z i p)=P (F 0) ∧ infDist (F 0) (K i)=dist (F 0) (Z i p)
  have pick(i:ℕ)(non:(K i).Nonempty):∃p,ok i p:=by
    obtain ⟨z,⟨⟨v,rfl⟩,eq⟩,near⟩:=(closed i).exists_infDist_eq_dist non (F 0)
    exact ⟨v,eq,near⟩
  let p:=fun i=>if h:∃v,ok i v then h.choose else q i
  have ours(i:ℕ){v:s.carrier}(w:P (Z i v)=P (F 0)):ok i (p i):=by
    have h:=pick i ⟨Z i v,mem_range_self v,w⟩
    dsimp only [p]
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨p,Metric.tendsto_nhds.mpr ?_,(has 1 zero_lt_one).mono (fun i ⟨v,iv,_⟩=>(ours i iv).1)⟩
  intro ε ep
  filter_upwards [has ε ep] with i ⟨v,iv,near⟩
  rw [dist_comm,←(ours i iv).2]
  apply (infDist_le_dist_of_mem (show Z i v∈K i from ⟨mem_range_self _,iv⟩)).trans_lt
  rwa [dist_comm]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.every_center_with_a_projected_lower_chord_has_an_original_mark_sequence_converging_to_it_on_its_exact_projected_fiber
