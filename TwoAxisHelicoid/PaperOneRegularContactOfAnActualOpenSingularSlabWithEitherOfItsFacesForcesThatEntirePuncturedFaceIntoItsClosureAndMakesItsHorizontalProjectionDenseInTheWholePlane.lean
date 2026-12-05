import TwoAxisHelicoid.PaperContactsOfTheActualStrictIntermediateSlabAreRelativelyOpenOnEitherPuncturedSecondarySingularPlaneByPositiveHarmonicHeightControl
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- A single regular face contact of strict interior material forces the
entire punctured face into the closure and prevents every open projected hole. -/
theorem one_regular_contact_on_either_face_of_a_secondary_singular_slab_forces_contacts_over_its_entire_punctured_face_and_dense_horizontal_projection_of_the_strict_slab
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,∀v:E3,v=lo ∨ v=hi →
      let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
      (∃y:E3,H y=H v ∧ y≠v ∧ y∈closure K) →
        (∀z:E3,H z=H v → z≠v → z∈closure K) ∧ Dense (P '' K) := by
  intro o b Y Z S H P L here lo low hi high v face K hit
  let U: Set E3:={y|H y=H v ∧ y≠v}
  let T:Set U:=(Subtype.val:U→E3) ⁻¹' closure K
  have closed:IsClosed T:=isClosed_closure.preimage continuous_subtype_val
  have opened:IsOpen T:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z zt
    obtain ⟨ρ,rp,all⟩:=all_true_strict_slab_contacts_on_either_punctured_secondary_singular_plane_propagate_through_a_whole_relative_neighborhood
      D nz wh flat normal p tp tz here lo low hi high v face z z.property.1 z.property.2 zt
    filter_upwards [continuous_subtype_val.continuousAt (ball_mem_nhds (z:E3) rp)] with u eu
    exact all u eu u.property.1
  obtain ⟨y,yh,yne,yc⟩:=hit
  let _:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp (the_affine_plane_of_a_unit_normal_punctured_at_its_mark_is_preconnected v n flat.1)
  have all:T=univ:=(show IsClopen T from ⟨closed,opened⟩).eq_univ ⟨⟨y,yh,yne⟩,yc⟩
  have whole(z:E3)(h:H z=H v)(ne:z≠v):z∈closure K:=show (⟨z,h,ne⟩:U)∈T from all.symm ▸ mem_univ _
  refine ⟨whole,?_⟩
  have sub:({P v}ᶜ:Set ℂ)⊆closure (P '' K):=by
    intro u neq
    let J:=concentrationPlaneInclusion flat.1
    let y:=v+J (u-P v)
    have py:P y=u:=by dsimp only [y];rw [map_add,(concentrationPlaneProjection_properties flat.1).1];abel
    have hy:H y=H v:=by
      have per:inner ℝ (J (u-P v)) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates flat.1) (u-P v)).property
      change inner ℝ n (v+J (u-P v))=_
      rw [inner_add_right,real_inner_comm (J (u-P v)) n,per,add_zero]
    have near:=whole y hy (fun e=>neq (py.symm.trans (congrArg P e)))
    rw [←py]
    exact mem_closure_image P.continuous.continuousAt near
  apply dense_iff_closure_eq.mpr
  have incl:=closure_minimal sub isClosed_closure
  rw [(dense_compl_singleton (P v)).closure_eq] at incl
  exact univ_subset_iff.mp incl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_regular_contact_on_either_face_of_a_secondary_singular_slab_forces_contacts_over_its_entire_punctured_face_and_dense_horizontal_projection_of_the_strict_slab
