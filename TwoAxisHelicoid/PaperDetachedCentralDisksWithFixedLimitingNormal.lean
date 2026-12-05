import TwoAxisHelicoid.PaperEscapingDetachedCentralDisksAcrossTheRawOrigin
import TwoAxisHelicoid.PaperFullSequenceCentralOneSidedNormalsOnShrinkingNeighborhoods
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

theorem unit_tangent_direction_in_closed_positive_halfspace (m n:E3)(un:‖m‖=1):
    ∃u:E3,‖u‖=1 ∧ inner ℝ u m=0 ∧ 0≤ inner ℝ u n:=by
  let v:=normalReferencePlaneCoordinates un (1:ℂ)
  have vu:‖(v:E3)‖=1:=by change ‖normalReferencePlaneCoordinates un (1:ℂ)‖=1;rw [LinearIsometryEquiv.norm_map,norm_one]
  have ort:inner ℝ (v:E3) m=0:=(normalReferencePlane_mem _ _).mp v.property
  by_cases pos:0≤ inner ℝ (v:E3) n
  · exact ⟨v,vu,ort,pos⟩
  · exact ⟨-(v:E3),by rw [norm_neg,vu],by rw [inner_neg_left,ort,neg_zero],by rw [inner_neg_left];linarith only [lt_of_not_ge pos]⟩

/-- A material graph spanning the central origin has the same unoriented
normal as the complete central plane. One off-origin point of the graph
is chosen in the closed upper hemisphere to fix this direction. -/
theorem detached_material_disks_across_origin_align_with_fixed_flat_plane
    {M:Type*}[TopologicalSpace M](Y:ℕ→M→E3)(N:M→E3)(core:M){n:E3}
    (unit:∀w,‖N w‖=1)
    (upper:∀K:Set E3,IsCompact K→(∀x∈K,x≠0 ∧ 0≤ inner ℝ x n)→∀ε>0,∃ρ>0,
      ∀ᶠ i:ℕ in atTop,∀q:M,∀z∈K,dist (Y i q) z<ρ→‖N q-n‖<ε ∨ ‖N q+n‖<ε)
    (disks:∀A T ε:ℝ,0<T→0<ε→∀ᶠ i:ℕ in atTop,Nonempty (DetachedFlatMaterialDisk (Y i) N core A T ε)):
    ∀A T ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∃D:DetachedFlatMaterialDisk (Y i) N core A T ε,
      ‖N D.p-n‖<ε ∨ ‖N D.p+n‖<ε:=by
  intro A T ε ep
  let K:=sphere (0:E3) 1 ∩ {z|0≤ inner ℝ z n}
  have ck:IsCompact K:=(isCompact_sphere _ _).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  obtain ⟨ρ,rp,control⟩:=upper K ck (fun z hz=>⟨fun eq=>by
    have h:dist z 0=1:=hz.1
    rw [eq,dist_self] at h
    norm_num at h,hz.2⟩) (ε/2) (half_pos ep)
  let δ:=min ρ (ε/2)
  have dp:0<δ:=lt_min rp (half_pos ep)
  have de:δ≤ε/2:=min_le_right _ _
  have small:δ≤ε:=de.trans (by linarith only [ep])
  let U:=max T 2
  have wide:1<U:=lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_right _ _)
  have up:0<U:=zero_lt_one.trans wide
  filter_upwards [disks A U δ up dp,control] with i ex all
  obtain ⟨E⟩:=ex
  let D:DetachedFlatMaterialDisk (Y i) N core A T ε:=⟨E.p,E.chart,E.center.trans_le small,E.root,
    E.continuous.mono (ball_subset_ball (le_max_left _ _)),fun u hu tan=>by
      obtain ⟨apart,near,normals,exactP⟩:=E.graph u (ball_subset_ball (le_max_left _ _) hu) tan
      exact ⟨apart,near.trans_le small,normals.trans_le small,exactP⟩⟩
  obtain ⟨u,uu,ort,pos⟩:=unit_tangent_direction_in_closed_positive_halfspace (N E.p) n (unit _)
  have inside:u∈ball 0 U:=mem_ball_zero_iff.mpr (uu ▸ wide)
  have inK:u∈K:=⟨show dist u 0=1 by rw [dist_zero_right,uu],pos⟩
  obtain ⟨_,near,tilt,_⟩:=E.graph u inside ort
  have rev:dist (N E.p) (N (E.chart u))<ε/2:=by rw [dist_comm,dist_eq_norm];exact tilt.trans_le de
  refine ⟨D,?_⟩
  change ‖N E.p-n‖<ε ∨ ‖N E.p+n‖<ε
  rcases all _ u inK (near.trans_le (min_le_left _ _)) with plus|minus
  · left
    rw [←dist_eq_norm] at plus ⊢
    exact (dist_triangle _ _ _).trans_lt (by linarith only [plus,rev])
  · right
    have h:dist (N (E.chart u)) (-n)<ε/2:=by simpa only [dist_eq_norm,sub_neg_eq_add] using minus
    rw [←sub_neg_eq_add,←dist_eq_norm]
    exact (dist_triangle _ _ _).trans_lt (by linarith only [h,rev])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_tangent_direction_in_closed_positive_halfspace
#print axioms TwoAxisHelicoid.Paper.detached_material_disks_across_origin_align_with_fixed_flat_plane

