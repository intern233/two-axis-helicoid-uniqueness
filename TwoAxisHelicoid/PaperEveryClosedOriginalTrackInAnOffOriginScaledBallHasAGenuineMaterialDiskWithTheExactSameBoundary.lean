import TwoAxisHelicoid.PaperOffOriginPhysicalEllipsoidDiskComponents
import TwoAxisHelicoid.PrescribedPlanarSchoenflies
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- An embedded physical circle confined to any prescribed genuine open
disk has an original open planar chart matching its boundary point by
point, including its given parameterization. -/
theorem a_closed_material_circle_in_a_true_open_disk_has_an_exact_schoenflies_filling
    {M:Type*}[TopologicalSpace M]{V:Set M}(op:IsOpen V)
    (disk:V ≃ₜ complexUnitDisk)(γ:sphere (0:ℂ) 1→M)(emb:IsEmbedding γ)
    (contained:range γ⊆V):
    ∃F:ℂ→M,IsOpenEmbedding F ∧ range F⊆V ∧ ∀t:sphere (0:ℂ) 1,F (t:ℂ)=γ t:=by
  let j:ℂ≃ₜ V:=(Homeomorph.unitBall (E:=ℂ)).trans disk.symm
  let g:sphere (0:ℂ) 1→V:=fun t=>⟨γ t,contained (mem_range_self t)⟩
  have ge:IsEmbedding g:=by
    exact IsEmbedding.subtypeVal.of_comp_iff.mp emb
  obtain ⟨k,eq⟩:=planar_schoenflies_between_parametrizations
    (fun t:sphere (0:ℂ) 1=>(t:ℂ)) (j.symm ∘ g) IsEmbedding.subtypeVal (j.symm.isEmbedding.comp ge)
  let f:=j ∘ k
  refine ⟨fun z=>(f z).1,op.isOpenEmbedding_subtypeVal.comp (j.isOpenEmbedding.comp k.isOpenEmbedding),?_,?_⟩
  · rintro q ⟨z,rfl⟩;exact (f z).2
  · intro t
    change (j (k (t:ℂ))).1=γ t
    rw [eq t]
    exact congrArg Subtype.val (j.apply_symm_apply (g t))

set_option maxHeartbeats 500000 in
/-- The original blowdown disks, before taking any geometric limit,
supply the exact filling of every simple closed material track inside
a fixed ball disjoint from the collapsed core. -/
theorem every_small_original_scale_fills_all_its_genuine_closed_material_tracks_away_from_the_origin
    (s:PaperSurface){a:ℕ→ℝ}(pos:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (c:E3){R:ℝ}(margin:R<‖c‖):
    ∀ᶠ i in atTop,∀γ:sphere (0:ℂ) 1→s.carrier,IsEmbedding γ→
      (∀t,a i • coordinateToEuclidean (s.position (γ t))∈ball c R)→
      ∃F:ℂ→s.carrier,IsOpenEmbedding F ∧ (∀z,a i • coordinateToEuclidean (s.position (F z))∈ball c R) ∧
        ∀t:sphere (0:ℂ) 1,F (t:ℂ)=γ t:=by
  have disks:=actual_off_origin_ellipsoid_eventually_has_disk_components s (ContinuousLinearEquiv.refl ℝ E3) a pos shr c R margin
  change ∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈ball c R → Nonempty (connectedComponentIn ((fun q=>a i • coordinateToEuclidean (s.position q)) ⁻¹' ball c R) p ≃ₜ complexUnitDisk) at disks
  let :LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  filter_upwards [disks] with i disks γ emb fit
  let X:=fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)
  let t:sphere (0:ℂ) 1:=⟨1,by simp⟩
  let V:=connectedComponentIn (X ⁻¹' ball c R) (γ t)
  have cx:Continuous X:=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  have op:IsOpen V:=(isOpen_ball.preimage cx).connectedComponentIn
  have rangeIn:range γ⊆V:=by
    have rank:1<Module.rank ℝ ℂ:=by rw [Complex.rank_real_complex];norm_num
    let :PreconnectedSpace (sphere (0:ℂ) 1):=isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank (0:ℂ) 1)
    exact (isPreconnected_range emb.continuous).subset_connectedComponentIn (mem_range_self t) (by rintro _ ⟨t,rfl⟩;exact fit t)
  obtain ⟨d⟩:=disks (γ t) (fit t)
  obtain ⟨F,fe,inside,eq⟩:=a_closed_material_circle_in_a_true_open_disk_has_an_exact_schoenflies_filling op d γ emb rangeIn
  exact ⟨F,fe,fun z=>connectedComponentIn_subset (X ⁻¹' ball c R) (γ t) (inside (mem_range_self z)),eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_small_original_scale_fills_all_its_genuine_closed_material_tracks_away_from_the_origin
