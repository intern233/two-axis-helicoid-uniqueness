import TwoAxisHelicoid.PaperAroundEachTrueNoncentralAffineFaceSingularityOfAnyActualBlowdownAllLowerOriginalLimitSheetsHaveOneTurnOrientationAndFiniteInvariantPositiveFiberRank
import TwoAxisHelicoid.PaperTheEntireSufficientlyLowSupportFiberAboveARegularRoundFirstMergerColumnSplitsIntoFinitelyManyGenuineOrientedPrimaryLeafTurnHistoriesCapturingEveryDescendingSampleSequence
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralPhysicalReturnOrbits
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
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
theorem on_each_regular_round_column_encircling_an_affine_face_singularity_the_entire_low_support_splits_into_finitely_many_genuine_same_leaf_return_rows
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n w:E3}{h₀:ℝ}(central:IsFlatBlowdownPlane D.atlas n 0)(flat:IsFlatBlowdownPlane D.atlas n h₀)(nc:h₀≠0)(ws:w∈D.P)(wh:inner ℝ w n=h₀)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n-h₀)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n-h₀),¬IsFlatBlowdownPlane D.atlas n (h₀+h)):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
    ∃η>0,∀δ>0,∃z:ℕ→E3,0<H (z 0) ∧ H (z 0)<δ ∧ StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
      ∃E:E3→E3→Prop,(E=D.affinePositiveFacePathReturn flat β η ∨ E=Function.swap (D.affinePositiveFacePathReturn flat β η)) ∧
        HasFiniteCofinalOrderedLeafReturnHistories D.atlas.leaf S H E z:=by
  classical
  intro P H τ R c inside σ regular level circle β S
  obtain ⟨η,ep,all⟩:=D.the_whole_shallow_support_on_each_regular_round_column_about_the_unique_noncentral_affine_face_singularity_has_one_turn_orientation_and_finite_invariant_full_fiber_rank central flat nc ws wh xr xp gap inside σ regular level circle
  refine ⟨η,ep,?_⟩
  intro δ dp
  obtain ⟨z,top,marks,dec,lim,E,dir,zedges,one,N,Np,counts,steps,covers⟩:=all δ dp
  let B(i:ℕ):={q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  have hpos(i:ℕ):0<H (z i):=(marks i).2.2.2
  have step(i:ℕ):∃g:B i≃B (i+1),∀q,E q.val (g q).val:=by
    obtain ⟨g,ok,_⟩:=steps i
    exact ⟨g,ok⟩
  have eql {u v:E3}(turn:D.affinePositiveFacePathReturn flat β η u v):D.atlas.leaf v=D.atlas.leaf u:=by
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

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.on_each_regular_round_column_encircling_an_affine_face_singularity_the_entire_low_support_splits_into_finitely_many_genuine_same_leaf_return_rows
