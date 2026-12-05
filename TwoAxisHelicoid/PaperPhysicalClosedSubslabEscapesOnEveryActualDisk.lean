import TwoAxisHelicoid.PaperActualAxialGapHasEmbeddedGlobalDiskCoordinate
import TwoAxisHelicoid.PaperCanonicalCompactTestRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- On an actual embedded disk relatively closed inside an open physical
slab, approaching the unit circle in a closed interior height range
forces the true spatial position to leave every compact ball. -/
theorem spatial_disk_closed_in_open_slab_escapes_each_closed_subslab
    {D:Set E3}(j:RiemannUnitDisk≃ₜD){W:ℂ→E3}(agree:∀z,(j z:E3)=W (z:ℂ))
    (h:E3→ℝ)(hc:Continuous h){lo hi:ℝ}
    (closedIn:∀y∈closure D,h y∈Ioo lo hi→y∈D):
    ∀b c:ℝ,lo<b→c<hi→∀R:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→h (W z)∈Icc b c→R<‖W z‖:=by
  intro b c lb cu R
  let C:=closedBall (0:E3) R ∩ h ⁻¹' Icc b c ∩ closure D
  have ck:IsCompact C:=((isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage hc)).inter_right isClosed_closure
  have cd:C⊆D:=fun y hy=>closedIn y hy.2 ⟨lb.trans_le hy.1.2.1,hy.1.2.2.trans_lt cu⟩
  let cp:Set D:=Subtype.val ⁻¹' C
  have eq:Subtype.val '' cp=C:=by ext y;exact ⟨fun ⟨w,hw,e⟩=>e ▸ hw,fun hy=>⟨⟨y,cd hy⟩,hy,rfl⟩⟩
  have cpk:IsCompact cp:=Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (eq ▸ ck)
  let K:=Subtype.val '' (j ⁻¹' cp)
  have kc:IsCompact K:=(j.isProperMap.isCompact_preimage cpk).image continuous_subtype_val
  have kD:K⊆complexUnitDisk:=fun _ ⟨w,_,e⟩=>e ▸ w.property
  obtain ⟨r,R',rp,ltR,small,big⟩:=canonical_compact_test_has_nested_radii (Or.inr rfl) kc kD
  have r1:r<1:=lt_trans ltR (by
    have rad:((R':ℂ)∈closedBall (0:ℂ) R'):=by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rp.trans ltR)]
    simpa only [complexUnitDisk,mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rp.trans ltR)] using big rad)
  refine ⟨r,r1,?_⟩
  intro z hz zr hw
  by_contra! bound
  let w:RiemannUnitDisk:=⟨z,hz⟩
  have y:j w∈cp:=by
    change (j w:E3)∈C
    rw [agree w]
    exact ⟨⟨by simpa only [mem_closedBall,dist_zero_right] using bound,hw⟩,subset_closure ((agree w) ▸ (j w).property)⟩
  have tiny:=small (show z∈K from ⟨w,y,rfl⟩)
  exact (lt_asymm zr) (by simpa only [mem_ball,dist_zero_right] using tiny)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spatial_disk_closed_in_open_slab_escapes_each_closed_subslab
