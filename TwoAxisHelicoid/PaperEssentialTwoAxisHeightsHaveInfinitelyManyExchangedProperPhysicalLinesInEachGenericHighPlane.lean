import TwoAxisHelicoid.PaperAnInvariantRealLineComponentOfAContinuousInvolutionContainsAFixedPoint
import TwoAxisHelicoid.PaperEachWholeActualGenericHighPlaneComponentIsAClosedEmbeddedProperLineInThreeSpace
import TwoAxisHelicoid.PaperInducedSchwarz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology Manifold ContDiff

/-- The essential-height alternative forces infinitely many distinct
proper embedded material lines in every generic high plane. Exactly the
component through its true axial point is invariant under the geometric
vertical half-turn; all remaining lines occur in disjoint exchanged pairs. -/
theorem every_generic_high_plane_of_an_essential_two_axis_height_contains_infinitely_many_exchanged_proper_lines
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0)→
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
    let L:={p:M|(p:E3) 2=c}
    ∃(a:L)(g:L≃ₜL),WithLp.ofLp (a.val:E3)=![0,0,c] ∧
      (∀q:L,WithLp.ofLp ((g q).val:E3)=halfTurnZ (WithLp.ofLp (q.val:E3))) ∧
      Involutive g ∧ (range (connectedComponent:L→Set L)).Infinite ∧
      (∀q:L,∃e:ℝ≃ₜconnectedComponent q,IsClosedEmbedding (fun t=>((e t).val.val:E3)) ∧ IsProperMap (fun t=>((e t).val.val:E3))) ∧
      (∀q:L,g q∈connectedComponent q ↔ a∈connectedComponent q):=by
  let _:=S
  intro E he Y essential
  obtain ⟨B,bct,D,many⟩:=an_essential_actual_height_differential_forces_infinitely_many_global_components_in_every_generic_high_physical_plane raw normal hS E he essential
  obtain ⟨C,cct,F,lines⟩:=the_whole_component_of_each_actual_generic_high_horizontal_plane_section_is_a_properly_embedded_real_line raw
  obtain ⟨_,r,_,_,_,inv,_,act,_⟩:=paper_induced_schwarz raw hS normal.continuous normal.unit ax az
  have hz(x:M):(r x:E3) 2=(x:E3) 2:=congrFun (act x) 2
  refine ⟨B∪C,bct.union cct,max D F,?_⟩
  intro c high cb L
  let a:L:=⟨⟨coordinateToEuclidean ![0,0,c],az ⟨c,rfl⟩⟩,rfl⟩
  let g:L≃ₜL:=r.subtype (fun x=>by change (x:E3) 2=c ↔ (r x:E3) 2=c;rw [hz])
  have giv:Involutive g:=fun x=>Subtype.ext (inv x.val)
  have loc(q:L):WithLp.ofLp ((g q).val:E3)=halfTurnZ (WithLp.ofLp (q.val:E3)):=act q.val
  have fa:g a=a:=by
    apply Subtype.ext
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    rw [loc]
    funext i
    fin_cases i <;> simp [a,halfTurnZ,coordinateToEuclidean]
  have unique(q:L)(fix:g q=q):q=a:=by
    have id:=loc q
    rw [fix] at id
    have x:=congrFun id 0
    have y:=congrFun id 1
    change (q.val:E3) 0= -(q.val:E3) 0 at x
    change (q.val:E3) 1= -(q.val:E3) 1 at y
    apply Subtype.ext
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change (q.val:E3) 0=0;linarith
    · change (q.val:E3) 1=0;linarith
    · exact q.property
  have realLine:=lines c ((le_max_right D F).trans_lt high) (fun h=>cb (Or.inr h))
  refine ⟨a,g,rfl,loc,giv,many c ((le_max_left D F).trans_lt high) (fun h=>cb (Or.inl h)),realLine,?_⟩
  intro q
  constructor
  · intro same
    obtain ⟨e,_,_⟩:=realLine q
    obtain ⟨p,member,eq⟩:=an_invariant_component_homeomorphic_to_the_real_line_of_a_continuous_involution_contains_a_fixed_point g g.continuous giv q e same
    exact unique p eq ▸ member
  · intro member
    have right:=g.continuous.mapsTo_connectedComponent q member
    rw [fa] at right
    rw [connectedComponent_eq member,←connectedComponent_eq right]
    exact mem_connectedComponent
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_generic_high_plane_of_an_essential_two_axis_height_contains_infinitely_many_exchanged_proper_lines
