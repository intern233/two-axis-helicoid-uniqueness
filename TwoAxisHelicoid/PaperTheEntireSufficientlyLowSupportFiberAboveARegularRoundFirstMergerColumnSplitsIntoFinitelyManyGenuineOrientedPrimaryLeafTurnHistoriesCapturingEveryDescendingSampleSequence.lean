import TwoAxisHelicoid.PaperEveryCofinalSequenceOfLowSupportSamplesHasACofinalSubsequenceInOneFixedTrueOrientedReturnOrbitFromTheSameFiniteFirstFiberBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- A finite family of genuine return orbits covers the low fiber, including subsequential tracking on each orbit. -/
def HasFiniteCofinalOrderedLeafReturnHistories {X:Type*}(leaf:X→Set X)(S:Set X)(H:X→ℝ)(E:X→X→Prop)(z:ℕ→X):Prop:=
  let B:=fun i:ℕ=>{q:X|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  (B 0).Finite ∧ ∃T:B 0→ℕ→X,(∀v,T v 0=v.val) ∧ (∀v i,E (T v i) (T v (i+1))) ∧
    (∀i,∃e:B 0≃B i,∀v,T v i=(e v).val) ∧ (∀v i,leaf (T v i)=leaf v.val) ∧ (∀v,Tendsto (H ∘ T v) atTop (𝓝 0)) ∧
    ∀p:ℕ→X,(∀k,p k∈S ∧ H (p k)<H (z 0))→Tendsto (H ∘ p) atTop (𝓝 0)→
      ∃v:B 0,∃f g:ℕ→ℕ,StrictMono f ∧ Tendsto g atTop atTop ∧ ∀k,p (f k)=T v (g k)

private theorem history_of_bands {X:Type*}(leaf:X→Set X)(S:Set X)(H:X→ℝ)(E:X→X→Prop)(z:ℕ→X)
    (hpos:∀i,0<H (z i))(dec:StrictAnti (H ∘ z))(lim:Tendsto (H ∘ z) atTop (𝓝 0))(eqleaf:∀{u v},E u v→leaf v=leaf u):
    let B:=fun i:ℕ=>{q:X|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
    (B 0).Finite→(∀i,∃e:B i≃B (i+1),∀q,E q.val (e q).val)→(∀p∈S,H p<H (z 0)→∃i,p∈B i)→HasFiniteCofinalOrderedLeafReturnHistories leaf S H E z:=by
  intro B finite step cover
  obtain ⟨T,start,edges,equi,null,sub⟩:=an_exact_finite_ordered_fiber_band_transport_splits_the_entire_bottom_fiber_into_finitely_many_cofinal_true_return_orbits H S E z hpos dec lim finite step cover
  refine ⟨finite,T,start,edges,equi,?_,null,sub⟩
  intro v i
  induction i with
  | zero=>rw [start]
  | succ i ih=>exact (eqleaf (edges v i)).trans ih

/-- One finite set of true coherent same-leaf histories on this prescribed regular round column captures every sequence in the entire positive bottom support fiber which tends to zero. This statement also remembers the primary leaf of each individual row. -/
theorem FirstMergerRawBlowdown.the_whole_low_fiber_above_a_regular_round_face_column_is_the_union_of_finitely_many_genuine_same_leaf_return_histories_and_each_sequence_tending_to_the_floor_has_one_fixed_row_subsequence
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
    ∃η>0,∀δ>0,∃z:ℕ→E3,0<H (z 0) ∧ H (z 0)<δ ∧ StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
      ∃E:E3→E3→Prop,(E=D.positiveFacePathReturn flat β η ∨ E=Function.swap (D.positiveFacePathReturn flat β η)) ∧
        HasFiniteCofinalOrderedLeafReturnHistories D.atlas.leaf S H E z:=by
  classical
  intro P H τ R c inside σ regular level circle β S
  obtain ⟨η,ep,all⟩:=D.the_turns_of_a_fixed_positive_primary_gap_leaf_about_any_nonzero_singularity_force_one_handedness_on_the_whole_lower_support_and_preserve_one_exact_positive_finite_full_fiber_rank_at_all_depths flat ws nz wh xr xp gap inside σ regular level circle
  refine ⟨η,ep,?_⟩
  intro δ dp
  obtain ⟨z,top,marks,dec,lim,E,dir,zedges,one,N,Np,counts,steps,covers⟩:=all δ dp
  let B(i:ℕ):={q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  have hpos(i:ℕ):0<H (z i):=(marks i).2.2.2
  have step(i:ℕ):∃g:B i≃B (i+1),∀q,E q.val (g q).val:=by
    obtain ⟨g,ok,_⟩:=steps i
    exact ⟨g,ok⟩
  have eql {u v:E3}(turn:D.positiveFacePathReturn flat β η u v):D.atlas.leaf v=D.atlas.leaf u:=by
    obtain ⟨γ,g0,g1,track⟩:=turn
    have mem:v∈D.atlas.leaf u:=by simpa only [g1] using (track 1).2.1
    exact (D.atlas.leaf_eq_or_disjoint _ _).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) mem)
  refine ⟨z,hpos 0,top,dec,lim,E,dir,history_of_bands D.atlas.leaf S H E z hpos dec lim ?_ (counts 0).1 step (fun p ps pt=>(covers p ps pt).exists)⟩
  intro u v edge
  rcases dir with forward|backward
  · rw [forward] at edge
    exact eql edge
  · rw [backward] at edge
    exact (eql edge).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.the_whole_low_fiber_above_a_regular_round_face_column_is_the_union_of_finitely_many_genuine_same_leaf_return_histories_and_each_sequence_tending_to_the_floor_has_one_fixed_row_subsequence
