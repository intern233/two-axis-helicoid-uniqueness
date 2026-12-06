import TwoAxisHelicoid.PaperAtEveryFixedHorizontalRadiusAllOriginalSecondarySuperlevelMaterialInsideTheFullVerticalCylinderIsCapturedByOneGenuineCompactSubsetOfTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem reversing_the_orientation_of_a_fixed_original_plane_preserves_every_actual_normal_and_material_sampling_limit {A:Type*}{X N:A→E3}{m:E3}
    (fixed:originalPlaneNormalLimitAtAllScales X N m):originalPlaneNormalLimitAtAllScales X N (-m):=by
  intro x perp ρ ε rp ep
  obtain ⟨δ,dp,all⟩:=fixed x (by simpa only [inner_neg_right,neg_eq_zero] using perp) ρ ε rp ep
  refine ⟨δ,dp,?_⟩
  intro a ha
  obtain ⟨p,near,tilt⟩:=all a ha
  exact ⟨p,near,by simpa only [sub_neg_eq_add,←sub_eq_add_neg] using tilt.symm⟩

theorem reversing_the_orientation_of_an_actual_spatial_plane_preserves_the_norm_of_its_physical_horizontal_projection
    {m:E3}(mu:‖m‖=1)(minus:‖-m‖=1)(x:E3):‖concentrationPlaneProjection minus x‖=‖concentrationPlaneProjection mu x‖:=by
  have radial(n:E3)(unit:‖n‖=1):‖concentrationPlaneProjection unit x‖=‖x-inner ℝ x n • n‖:=by
    have dec:concentrationPlaneInclusion unit (concentrationPlaneProjection unit x)+inner ℝ x n • n=x:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1 _
    exact ((concentrationPlaneProjection_properties unit).2.2.2 _).symm.trans (congrArg norm (eq_sub_of_add_eq dec))
  rw [radial,radial,inner_neg_right,neg_smul,smul_neg,neg_neg]

/-- A full component disjoint from an enlarged compact core is already a
full component of the open cylinder exterior; the exact radius cutoff
and the collection of other marked compact data are arbitrary. -/
theorem any_whole_open_component_avoiding_a_compact_core_containing_every_secondary_point_inside_a_cutoff_is_unchanged_by_that_cutoff
    {A:Type*}[TopologicalSpace A]{U:Set A}{h:A→ℝ}{R:ℝ}{K:Set A}{o p:A}
    (inK:o∈K)(trap:∀q∈U,h q≤R→q∉connectedComponentIn U o→q∈K)
    (inside:p∈U)(escape:Disjoint (connectedComponentIn U p) K):
    p∉connectedComponentIn U o ∧ (∀q∈connectedComponentIn U p,R<h q) ∧
      connectedComponentIn {q:A|q∈U ∧ R<h q} p=connectedComponentIn U p:=by
  have miss:=Set.disjoint_left.mp escape
  have secondary(q:A)(qC:q∈connectedComponentIn U p):q∉connectedComponentIn U o:=by
    intro qo
    have same:connectedComponentIn U p=connectedComponentIn U o:=(connectedComponentIn_eq qC).trans (connectedComponentIn_eq qo).symm
    have ou:o∈U:=connectedComponentIn_nonempty_iff.mp ⟨q,qo⟩
    exact miss (same ▸ mem_connectedComponentIn ou) inK
  have far(q:A)(qC:q∈connectedComponentIn U p):R<h q:=by
    by_contra! small
    exact miss qC (trap q (connectedComponentIn_subset U p qC) small (secondary q qC))
  refine ⟨secondary p (mem_connectedComponentIn inside),far,Subset.antisymm (connectedComponentIn_mono p (fun q hq=>hq.1)) ?_⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn inside) (fun q hq=>⟨connectedComponentIn_subset U p hq,far q hq⟩)

theorem for_any_original_physical_height_cutoff_radius_and_other_compact_data_one_common_compact_core_makes_every_whole_positive_or_negative_phase_avoiding_it_a_whole_single_component_of_the_same_cylinder_exterior
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c R:ℝ)(J:Set s.carrier)(compact:IsCompact J):
    let X:=coordinateToEuclidean ∘ s.position
    let F:=fun q:s.carrier=>‖concentrationPlaneProjection mu (X q)‖
    let H:=fun q:s.carrier=>inner ℝ (X q) m
    let U:={q:s.carrier|c<H q}
    let V:={q:s.carrier|H q<c}
    ∃K:Set s.carrier,IsCompact K ∧ J⊆K ∧
       (∀p∈U,Disjoint (connectedComponentIn U p) K→ (∀q∈connectedComponentIn U p,R<F q) ∧ connectedComponentIn {q:s.carrier|q∈U ∧ R<F q} p=connectedComponentIn U p) ∧
       (∀p∈V,Disjoint (connectedComponentIn V p) K→ (∀q∈connectedComponentIn V p,R<F q) ∧ connectedComponentIn {q:s.carrier|q∈V ∧ R<F q} p=connectedComponentIn V p):=by
  intro X F H U V
  have minus:‖-m‖=1:=by rw [norm_neg,mu]
  have inv:=reversing_the_orientation_of_a_fixed_original_plane_preserves_every_actual_normal_and_material_sampling_limit fixed
  obtain ⟨o,_,plus⟩:=for_each_fixed_floor_and_horizontal_cylinder_all_material_inside_that_cylinder_of_every_secondary_original_positive_component_lies_in_a_common_compact_set_of_the_original_surface s normal mu fixed c
  obtain ⟨v,_,minusK⟩:=for_each_fixed_floor_and_horizontal_cylinder_all_material_inside_that_cylinder_of_every_secondary_original_positive_component_lies_in_a_common_compact_set_of_the_original_surface s normal minus inv (-c)
  obtain ⟨A,ca,oa,pa⟩:=plus R
  obtain ⟨B,cb,vb,pb⟩:=minusK R
  let K:=J∪(A∪B)
  have negH(q:s.carrier):inner ℝ (X q) (-m)= -H q:=inner_neg_right _ _
  have negR(q:s.carrier):‖concentrationPlaneProjection minus (X q)‖=F q:=reversing_the_orientation_of_an_actual_spatial_plane_preserves_the_norm_of_its_physical_horizontal_projection mu minus _
  have negV:{w:s.carrier|-c < inner ℝ (X w) (-m)}=V:=by ext w;change (-c < inner ℝ (X w) (-m))↔H w<c;rw [negH,neg_lt_neg_iff]
  refine ⟨K,compact.union (ca.union cb),subset_union_left,?_,?_⟩
  · intro p pu escape
    exact (any_whole_open_component_avoiding_a_compact_core_containing_every_secondary_point_inside_a_cutoff_is_unchanged_by_that_cutoff (show o∈K from Or.inr (Or.inl oa)) (fun q qu small sec=>Or.inr (Or.inl (pa q small qu sec))) pu escape).2
  · intro p pv escape
    apply And.right (a:=p∉connectedComponentIn V v)
    apply any_whole_open_component_avoiding_a_compact_core_containing_every_secondary_point_inside_a_cutoff_is_unchanged_by_that_cutoff (show v∈K from Or.inr (Or.inr vb)) _ pv escape
    intro q qv small out
    apply Or.inr (Or.inr _)
    apply pb q (negR q ▸ small)
    · change -c < inner ℝ (X q) (-m);rw [negH,neg_lt_neg_iff];exact qv
    · change q∉connectedComponentIn {w:s.carrier|-c < inner ℝ (X w) (-m)} v;rw [negV];exact out
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.reversing_the_orientation_of_a_fixed_original_plane_preserves_every_actual_normal_and_material_sampling_limit
#print axioms TwoAxisHelicoid.Paper.reversing_the_orientation_of_an_actual_spatial_plane_preserves_the_norm_of_its_physical_horizontal_projection
#print axioms TwoAxisHelicoid.Paper.any_whole_open_component_avoiding_a_compact_core_containing_every_secondary_point_inside_a_cutoff_is_unchanged_by_that_cutoff
#print axioms TwoAxisHelicoid.Paper.for_any_original_physical_height_cutoff_radius_and_other_compact_data_one_common_compact_core_makes_every_whole_positive_or_negative_phase_avoiding_it_a_whole_single_component_of_the_same_cylinder_exterior
