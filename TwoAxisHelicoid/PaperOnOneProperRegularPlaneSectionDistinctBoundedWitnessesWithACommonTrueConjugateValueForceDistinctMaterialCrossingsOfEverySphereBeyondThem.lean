import TwoAxisHelicoid.PaperInfinitelyManyDistinctProperPhysicalLinesInOneHeightForceArbitraryTrueSphereCrossingMultiplicityEventually
import TwoAxisHelicoid.PaperOpenRealCoordinateLineParametrization
import TwoAxisHelicoid.PaperRegularRealHeightComponentsSeparateEveryExactComplexFiberOnTheActualAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
theorem distinct_material_witnesses_at_one_regular_complex_height_in_a_proper_whole_plane_level_force_distinct_actual_sphere_crossings_at_every_radius_larger_than_the_witnesses
    {P:Type*}[TopologicalSpace P][T2Space P](X:P→E3)(ix:Injective X)
    {M:Set E3}(inside:∀q,X q∈M)(h:E3→ℝ)(u v:P→ℝ)(realq:∀q,u q=h (X q))(c:ℝ):
    let L:=u ⁻¹' {c}
    IsProperMap (fun p:L=>X p.val) →
    (∀p:L,IsLocalHomeomorphOn (fun q=>(u q,v q)) {p.val}) →
    ∀{n:ℕ}(p:Fin n→L),Injective p → ∀(y R:ℝ),(∀j,v (p j).val=y) → (∀j,‖X (p j).val‖<R) →
      c∈physicalLevelsWithManyCrossings h (M∩sphere 0 R) n:=by
  classical
  intro L proper reg n p ip y R same small
  let C (j:Fin n):=connectedComponent (p j)
  have coord(j:Fin n):IsOpenEmbedding (fun q:C j=>v q.val.val):=(real_conjugate_embeds_regular_component u v (p j) (fun q _=>reg q)).1
  have line(j:Fin n):Nonempty (ℝ≃ₜC j):=by
    let _ : ConnectedSpace (C j):=isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    exact open_real_coordinate_gives_real_line (coord j)
  let e(j:Fin n):ℝ≃ₜC j:=(line j).some
  let γ(j:Fin n)(t:ℝ):E3:=X (e j t).val.val
  have hit(j:Fin n):∃t:ℝ,‖γ j t‖=R:=by
    let a:C j:=⟨p j,mem_connectedComponent⟩
    have pro:IsProperMap (γ j):=(proper.comp isClosed_connectedComponent.isClosedEmbedding_subtypeVal.isProperMap).comp (e j).isClosedEmbedding.isProperMap
    have b:‖γ j ((e j).symm a)‖<R:=by simpa only [γ,Homeomorph.apply_symm_apply] using small j
    obtain ⟨⟨t,_,eq⟩,_⟩:=both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere (γ j) pro _ b
    exact ⟨t,eq⟩
  choose t eq using hit
  refine ⟨fun j=>γ j (t j),?_,?_⟩
  · intro j k agree
    have qq:(e j (t j)).val=(e k (t k)).val:=Subtype.ext (ix agree)
    have left:connectedComponent (p j)=connectedComponent ((e j (t j)).val):=connectedComponent_eq (e j (t j)).property
    have right:connectedComponent (p k)=connectedComponent ((e k (t k)).val):=connectedComponent_eq (e k (t k)).property
    rw [qq] at left
    have inclu:p k∈C j:=by
      change p k∈connectedComponent (p j)
      rw [left.trans right.symm]
      exact mem_connectedComponent
    have pair:(⟨p j,mem_connectedComponent⟩:C j)=⟨p k,inclu⟩:=(coord j).injective ((same j).trans (same k).symm)
    exact ip (congrArg Subtype.val pair)
  · intro j
    exact ⟨⟨inside _,mem_sphere_zero_iff_norm.mpr (eq j)⟩,(realq _).symm.trans (e j (t j)).val.property⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_material_witnesses_at_one_regular_complex_height_in_a_proper_whole_plane_level_force_distinct_actual_sphere_crossings_at_every_radius_larger_than_the_witnesses
