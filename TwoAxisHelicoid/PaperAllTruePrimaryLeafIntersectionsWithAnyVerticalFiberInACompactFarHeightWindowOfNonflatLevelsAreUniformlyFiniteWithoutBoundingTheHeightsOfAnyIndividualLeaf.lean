import TwoAxisHelicoid.PaperFarAboveTheProjectionCylinderTheEntireNonflatRegularFirstMergerSupportHasLocallyInjectiveProjectionAtAllPointsInABoundedHeightWindowWithoutBoundingAnyLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A common integer bounds all projected fibers of the whole support
in a compact window of nonflat regular heights. The bound is independent
of the horizontal base point and no whole-leaf height bound enters. -/
theorem in_every_compact_exterior_window_of_regular_nonflat_levels_the_entire_first_merger_support_has_a_uniform_finite_bound_on_all_projection_fibers
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){H:ℝ}(hp:0<H):
    ∃R>0,∀K:Set E3,IsCompact K →
    (∀x∈K∩D.L,R<‖P x‖ ∧ |inner ℝ x n|≤H ∧ ¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)) →
    ∃N:ℕ,∀b:ℂ,∀k:ℕ,∀u:Fin k→E3,Injective u → (∀j,u j∈K∩D.L ∧ P (u j)=b) → k≤N := by
  classical
  obtain ⟨R,rp,charts⟩:=far_enough_from_the_axis_the_horizontal_projection_is_injective_on_a_spatial_neighborhood_of_every_bounded_nonflat_height_point_of_a_first_merger_support D flat normal P pn split hp
  refine ⟨R,rp,?_⟩
  intro K ck window
  let S:=K∩D.L
  have compact:IsCompact S:=ck.inter_right D.lClosed
  have neighborhoods(x:S):∃U∈𝓝 x.val,InjOn P (U∩D.L):=by
    obtain ⟨far,bounded,gap⟩:=window _ x.property
    have xr:x.val∈D.L\D.P:=by
      refine ⟨x.property.2,?_⟩
      intro xs
      by_cases zero:x.val=0
      · exact gap (by rw [zero,inner_zero_left];exact flat)
      · exact gap (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat x.val xs zero)
    exact charts x.val xr far bounded gap
  choose U nb inject using neighborhoods
  obtain ⟨J,covers⟩:=compact.elim_nhds_subcover' (fun y hy=>U ⟨y,hy⟩) (fun y hy=>nb ⟨y,hy⟩)
  refine ⟨J.card,?_⟩
  intro b k u ui hit
  have choice(j:Fin k):∃i:J,u j∈U i.val:=by
    obtain ⟨i,hi⟩:=mem_iUnion.mp (covers (hit j).1)
    obtain ⟨ij,wh⟩:=mem_iUnion.mp hi
    exact ⟨⟨i,ij⟩,wh⟩
  choose f inside using choice
  have fi:Injective f:=by
    intro p q same
    apply ui
    apply inject (f p).val ⟨inside p,(hit p).1.2⟩ ⟨same ▸ inside q,(hit q).1.2⟩
    exact (hit p).2.trans (hit q).2.symm
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f fi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_compact_exterior_window_of_regular_nonflat_levels_the_entire_first_merger_support_has_a_uniform_finite_bound_on_all_projection_fibers
