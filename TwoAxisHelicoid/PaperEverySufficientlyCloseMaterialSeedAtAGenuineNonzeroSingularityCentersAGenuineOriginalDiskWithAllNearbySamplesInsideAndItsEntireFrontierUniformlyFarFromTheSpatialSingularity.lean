import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
import TwoAxisHelicoid.PaperAtEverySmallerPrescribedMacroscopicRadiusTheSameUniformRankBoundForAnActualOrderedFlatLevelSpiralPersistsAlongTheWholeOriginalTurnAndItsProportionalTrueTransverseBuffer
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem about_a_genuine_nonzero_singularity_every_close_enough_actual_center_at_every_late_scale_has_one_cut_original_disk_containing_all_nearby_material_with_its_entire_frontier_uniformly_far_from_the_singularity
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)){z:E3}(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    {R:ℝ}(rp:0<R)(rs:R<‖z‖/16):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃b>0,b≤R ∧ ∀ᶠ i in atTop,∀p:s.carrier,dist (X i p) z<b → ∃T∈Ioo (4*R) (5*R),
      let V:=connectedComponentIn ((X i) ⁻¹' ball (X i p) T) p
      p∈V ∧ ThinSlabVerticalDisk s.carrier (fun q=>a i • s.position q-a i • s.position p) V (T/2) 2 ∧
        (∀q:s.carrier,dist (X i q) z<b → q∈V) ∧ ∀q∈frontier V,3*R<dist (X i q) z:=by
  intro X
  obtain ⟨δ,dp,joined⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap shr nz sing R rp
  obtain ⟨B,bp,disks⟩:=paper_dilated_centered_disks s
  let b:=min δ R
  have bs:0<b:=lt_min dp rp
  have zn:=norm_pos_iff.mpr nz
  have tend:Tendsto (fun i=>a i*B) atTop (𝓝 0):=by simpa only [zero_mul] using shr.mul_const B
  refine ⟨b,bs,min_le_right _ _,?_⟩
  filter_upwards [joined,tend.eventually_lt_const (show 0<‖z‖/4 by positivity)] with i join slow
  intro p near
  have np:dist (X i p) z<R:=near.trans_le (min_le_right _ _)
  have tri:=dist_triangle z (X i p) 0
  rw [dist_zero_right,dist_zero_right,dist_comm z] at tri
  have far:a i*B+5*R≤‖X i p‖:=by linarith only [slow,tri,np,rs,zn,rp]
  obtain ⟨T,Tlim,pin,disk,_⟩:=disks (a i) (ap i) R rp p far
  refine ⟨T,Tlim,pin,disk,?_,?_⟩
  · intro q qz
    obtain ⟨γ,within⟩:=join p q (mem_ball.mpr (near.trans_le (min_le_left _ _))) (mem_ball.mpr (qz.trans_le (min_le_left _ _)))
    have dom:range γ⊆(X i) ⁻¹' ball (X i p) T:=by
      rintro _ ⟨t,rfl⟩
      have dx:dist (X i (γ t)) z<R:=mem_ball.mp (within t)
      exact mem_ball.mpr (by linarith only [dist_triangle (X i (γ t)) z (X i p),(dist_comm (X i p) z) ▸ np,dx,Tlim.1,rp])
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn (show p∈range γ from ⟨0,γ.source⟩) dom ⟨1,γ.target⟩
  · intro q qb
    have surf:=disk.frontierOnSphere q qb
    have edge:dist (X i q) (X i p)=T:=by
      have eq:=mem_sphere.mp surf
      change dist (coordinateToEuclidean (a i • s.position q-a i • s.position p)) 0=2*(T/2) at eq
      rw [map_sub,map_smul,map_smul,dist_zero_right,←dist_eq_norm] at eq
      exact eq.trans (by ring)
    linarith only [dist_triangle (X i q) z (X i p),(dist_comm (X i p) z) ▸ np,edge,Tlim.1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.about_a_genuine_nonzero_singularity_every_close_enough_actual_center_at_every_late_scale_has_one_cut_original_disk_containing_all_nearby_material_with_its_entire_frontier_uniformly_far_from_the_singularity
