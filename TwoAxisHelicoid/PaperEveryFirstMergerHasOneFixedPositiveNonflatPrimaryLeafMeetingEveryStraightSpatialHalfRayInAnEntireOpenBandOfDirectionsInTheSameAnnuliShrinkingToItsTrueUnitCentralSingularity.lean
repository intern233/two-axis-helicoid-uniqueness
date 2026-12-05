import TwoAxisHelicoid.PaperEveryFixedPositivePrimaryLeafAccumulatingAtANonzeroBasalGapSingularityRealizesEveryRayOfEachSufficientlyShallowPhysicalConeSimultaneouslyInArbitrarilySmallAnnuliOfOneUniformRatio
import TwoAxisHelicoid.PaperEveryFirstMergerHasOneFixedActualPrimaryLeafWithInverseHeightCurvatureAtArbitrarilySmallScalesAboveTheSameTrueUnitSingularityWithoutAnyPositiveCappingPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_first_merger_forces_one_fixed_positive_nonflat_leaf_to_meet_every_straight_spatial_ray_in_a_full_band_of_directions_in_the_same_bounded_ratio_annuli_converging_to_its_true_central_unit_contact
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃n:E3,∃flat:IsFlatBlowdownPlane D.atlas n 0,∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃y∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) ∧ (∀z∈D.atlas.leaf y,0< inner ℝ z n) ∧
      ∃J>(1:ℝ),∃η>(0:ℝ),∀δ∈Ioo (0:ℝ) η,∀R>(0:ℝ),∃ρ>(0:ℝ),J*ρ<R ∧
        ∀u:ℂ,‖u‖=1 → ∀d∈Icc δ (2*δ),∃r∈Icc ρ (J*ρ),
          w+r • (concentrationPlaneInclusion flat.1 u+d • n)∈D.atlas.leaf y:=by
  obtain ⟨m,flat,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨C,cp,hot⟩:=every_first_merger_has_one_fixed_nonflat_actual_primary_leaf_with_nonvanishing_scale_invariant_curvature_arbitrarily_deep_in_one_cone_at_the_same_unit_contact
  obtain ⟨n,_,cn,w,ws,wh,wu,H,hp,_,gap,_,_,y,yr,nonflat,positive,marks⟩:=hot D flat normal
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  have approach:w∈closure (D.atlas.leaf y):=by
    rw [Metric.mem_closure_iff]
    intro R Rp
    obtain ⟨t,⟨p,near,_⟩,small⟩:=(marks.and_eventually (Ioo_mem_nhdsGT (div_pos Rp cp))).exists
    refine ⟨p.position,p.mem_leaf,?_⟩
    rw [dist_comm]
    exact near.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ cp).mp small.2)
  have nz:w≠0:=by rintro rfl;rw [norm_zero] at wu;norm_num at wu
  obtain ⟨J,jp,η,ep,rays⟩:=on_every_fixed_positive_primary_leaf_accumulating_at_a_nonzero_basal_gap_singularity_each_sufficiently_shallow_physical_cone_has_all_its_rays_hit_simultaneously_in_arbitrarily_small_annuli_of_a_single_bounded_ratio D
  refine ⟨n,cn,w,ws,wh,wu,y,yr,nonflat,positive,J,jp,η,ep,?_⟩
  intro δ ds R Rp
  obtain ⟨ρ,rp,bnd,hits⟩:=rays ws nz wh cn yr positive approach ⟨H,hp,gap⟩ δ ds R Rp
  refine ⟨ρ,rp,bnd,?_⟩
  intro u un d dr
  obtain ⟨q,ql,r,rr,proj,height⟩:=hits u un d dr
  let P:=concentrationPlaneProjection cn.1
  let E:=concentrationPlaneInclusion cn.1
  have orth(v:E3):E (P v)=v-inner ℝ v n • n:=by
    change (((normalReferencePlaneCoordinates cn.1) ((normalReferencePlaneCoordinates cn.1).symm ((normalReferencePlane n).orthogonalProjectionOnto v)):normalReferencePlane n):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection cn.1,fixedNormalProjection_apply]
    rfl
  have proj':P (q-w)=r • u:=proj
  have eq:=orth (q-w)
  rw [proj',map_smul,height] at eq
  refine ⟨r,rr,?_⟩
  have spatial:w+r • (E u+d • n)=q:=by rw [smul_add,eq,smul_smul,mul_comm r d];abel
  exact spatial ▸ ql
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_forces_one_fixed_positive_nonflat_leaf_to_meet_every_straight_spatial_ray_in_a_full_band_of_directions_in_the_same_bounded_ratio_annuli_converging_to_its_true_central_unit_contact
