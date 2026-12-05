import TwoAxisHelicoid.PaperAroundEveryNonzeroCentralSingularityTheLowTurnsOfOneFixedPrimaryGapLeafForceACommonHandednessOnAllLowerSupportAndPreserveTheExactSamePositiveFiniteFullFiberRankForever
import TwoAxisHelicoid.PaperEveryActualSingleLeafThroughANonflatHeightHasAGlobalEmbeddedHarmonicConformalUnitDiskParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

/-- No other leaf or singular point can occur in the closure of this individual embedded leaf at any nonflat height. This holds for the entire nonflat-height locus simultaneously. The disk parameter is proper over every compact spatial set contained in that locus. -/
theorem FirstMergerRawBlowdown.the_physical_disk_of_any_actual_leaf_through_a_nonflat_height_is_closed_at_all_nonflat_heights_and_is_proper_over_all_compact_subsets_of_their_union
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)
    (xf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ n x)):
    let U:={z:E3|¬IsFlatBlowdownPlane D.atlas n (inner ℝ n z)}
    IsOpen U ∧ closure (D.atlas.leaf x) ∩ U = D.atlas.leaf x ∧
      ∃(j:RiemannUnitDisk≃ₜ(D.atlas.leaf x))(Z:ℂ→E3),(∀w,(j w:E3)=Z (w:ℂ)) ∧
        (∀z∈complexUnitDisk,HarmonicAt Z z ∧
          (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z Complex.I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z Complex.I‖) ∧ Injective (fderiv ℝ Z z)) ∧
        ∀K:Set E3,IsCompact K→K⊆U→IsCompact ((fun w:RiemannUnitDisk=>Z (w:ℂ)) ⁻¹' K):=by
  classical
  intro U
  let J:={c:ℝ|IsFlatBlowdownPlane D.atlas n c}
  have jc:IsClosed J:=the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat.1
  have op:IsOpen U:=jc.isOpen_compl.preimage (continuous_const.inner continuous_id)
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have ns(z:E3)(hz:z∈U):z∉D.P:=by
    intro sing
    apply hz
    by_cases zero:z=0
    · simpa only [zero,inner_zero_right] using flat
    rw [real_inner_comm z n]
    exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat z sing zero
  have nd(z:E3)(hz:z∈D.L∩U):¬HasDoubleNormalSheets s N a D.l D.P D.L z:=by
    intro double
    apply hz.2
    rw [real_inner_comm z n]
    exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nc unit orth flat double
  have clean:=single_sheet_leaf_closed_in_regular_open_set D.finer D.atlas D.regular D.hits D.outside nc unit orth op ns nd (show x∈D.L∩U from ⟨xr.1,xf⟩)
  have xf':¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n):=by rwa [real_inner_comm n x]
  have all:D.atlas.leaf x⊆U:=by
    intro z zl fz
    have fz':IsFlatBlowdownPlane D.atlas n (inner ℝ z n):=by rw [real_inner_comm n z];exact fz
    have ne:inner ℝ x n≠inner ℝ z n:=fun e=>xf' (e ▸ fz')
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside fz' xr ne with pos|neg
    · exact (pos z zl).false
    · exact (neg z zl).false
  have eq:closure (D.atlas.leaf x)∩U=D.atlas.leaf x:=clean.trans (inter_eq_left.mpr all)
  obtain ⟨j,Z,real,geo⟩:=every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xf'
  refine ⟨op,eq,j,Z,real,geo,?_⟩
  intro K kc ku
  have k':IsCompact (K∩D.atlas.leaf x):=by
    have ex:K∩D.atlas.leaf x=K∩closure (D.atlas.leaf x):=by
      ext z
      exact ⟨fun h=>⟨h.1,subset_closure h.2⟩,fun h=>⟨h.1,eq ▸ (show z∈closure (D.atlas.leaf x)∩U from ⟨h.2,ku h.1⟩)⟩⟩
    exact ex ▸ kc.inter_right isClosed_closure
  have inLeaf:IsCompact ((Subtype.val:D.atlas.leaf x→E3) ⁻¹' K):=by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    simpa only [image_preimage_eq_inter_range,Subtype.range_coe] using k'
  have eqf:(fun w:RiemannUnitDisk=>Z (w:ℂ))=Subtype.val ∘ j:=funext (fun w=>(real w).symm)
  rw [eqf,preimage_comp]
  exact j.isProperMap.isCompact_preimage inLeaf
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.the_physical_disk_of_any_actual_leaf_through_a_nonflat_height_is_closed_at_all_nonflat_heights_and_is_proper_over_all_compact_subsets_of_their_union

