import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialProjectionSectionOfTheOriginalDilatedSurfaceHasARealAnalyticPhysicalHeightAtEveryInteriorPoint
import TwoAxisHelicoid.PaperTheDesignatedDetachedFirstMergerSeedLiesOnOneFixedProjectedMaterialDiskOfVanishingLipschitzSlope
import TwoAxisHelicoid.PaperEveryMaterialSequenceInTheDesignatedSubcriticalFirstMergerComponentEscapesEveryFixedOriginalCompactSet
import TwoAxisHelicoid.PaperEveryFirstMergerSeedHasItsOwnActualPlanarHarmonicDiskAndTransverseSmallMaterialSectionsRelativeToEveryCentralPlane
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A real intersection with the exact normal line at the fixed spatial origin,
on the specified initially detached sheet, occurs at an intermediate physical
radius tending to infinity, while its first-merger radius tends to zero. -/
theorem FirstMergerRawBlowdown.one_fixed_analytic_low_slope_detached_disk_with_an_escaping_axis_anchor
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (w:s.carrier)=>a i • X w
    ∃r>0,∃φ:ℕ→ℂ→s.carrier,
       (∀ᶠ i in (D.l:Filter ℕ),ContinuousOn (φ i) (closedBall 0 r) ∧ D.marks.point i∈φ i '' ball 0 r ∧ (∀z∈closedBall (0:ℂ) r,concentrationPlaneProjection flat.1 (Y i (φ i z))=z) ∧ ∀z∈ball (0:ℂ) r,AnalyticAt ℝ (fun w=>inner ℝ m (Y i (φ i w))) z) ∧
       (∀ε:ℝ,0<ε→∀ᶠ i in (D.l:Filter ℕ),∀z∈closedBall (0:ℂ) r,∀w∈closedBall (0:ℂ) r,|inner ℝ m (Y i (φ i z))-inner ℝ m (Y i (φ i w))|≤ε*dist z w) ∧
       let p:=fun i=>φ i 0
       Tendsto (fun i=>‖X (p i)‖) (D.l:Filter ℕ) atTop ∧
       Tendsto (fun i=>a i*‖X (p i)‖) (D.l:Filter ℕ) (𝓝 0) ∧
       ∀ᶠ i in (D.l:Filter ℕ),X (p i)=inner ℝ (X (p i)) m • m ∧
        p i∈connectedComponentIn ((fun t=>a i • X t) ⁻¹' ball 0 1) (D.marks.point i):=by
  intro X Y
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  have proj(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply];rfl
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨r,rp,r1,φ,good,low,lip⟩:=every_actual_first_merger_seed_has_a_fixed_projected_material_disk_with_vanishing_lipschitz_slope_of_physical_height D normal flat
  let W:=closedBall (0:ℂ) r
  let p:=fun i=>φ i 0
  have data:∀ᶠ i in (D.l:Filter ℕ),X (p i)=inner ℝ (X (p i)) m • m ∧ p i∈connectedComponentIn ((Y i) ⁻¹' ball 0 1) (D.marks.point i):=by
    filter_upwards [good,low (1-r) (sub_pos.mpr r1)] with i g small
    have decomp(z:ℂ)(hz:z∈W):Y i (φ i z)=J z+(inner ℝ (Y i (φ i z)) m) • m:=by
      have h:=proj (Y i (φ i z))
      rw [(g.2.2 z hz).1] at h;exact (eq_sub_iff_add_eq.mp h).symm
    have z0:(0:ℂ)∈W:=mem_closedBall_self rp.le
    constructor
    · have h:=decomp 0 z0
      simp only [map_zero,zero_add,Y,real_inner_smul_left,mul_smul] at h
      exact (smul_right_injective _ (D.marks.positive i).ne') h
    · have image:IsPreconnected (φ i '' W):=isPreconnected_closedBall.image _ g.1
      apply image.subset_connectedComponentIn (g.2.1.imp fun z h=>⟨ball_subset_closedBall h.1,h.2⟩) _ (mem_image_of_mem _ z0)
      rintro _ ⟨z,hz,rfl⟩
      change ‖Y i (φ i z)-0‖<1
      rw [sub_zero,decomp z hz]
      have u:=norm_add_le (J z) (inner ℝ (Y i (φ i z)) m • m)
      have iso:‖J z‖=‖z‖:=(concentrationPlaneProjection_properties flat.1).2.2.2 _
      rw [iso,norm_smul,Real.norm_eq_abs,flat.1,mul_one] at u
      have tiny:|inner ℝ (Y i (φ i z)) m|<1-r:=by rw [real_inner_comm];exact small z hz
      linarith [mem_closedBall_zero_iff.mp hz]
  refine ⟨r,rp,φ,good.mono (fun i row=>⟨row.1,row.2.1,(fun z hz=>(row.2.2 z hz).1),a_true_continuous_transverse_projection_section_of_a_dilated_material_surface_has_analytic_height s normal flat.1 (D.marks.positive i) isOpen_ball (row.1.mono ball_subset_closedBall) (fun z hz=>(row.2.2 z (ball_subset_closedBall hz)).1) (fun z hz=>(row.2.2 z (ball_subset_closedBall hz)).2)⟩),lip,tendsto_atTop.mpr (fun H=>?_ ),?_,data⟩
  · filter_upwards [D.entire_detached_component_escapes_fixed_physical_balls H,data] with i far hit
    exact (far _ hit.2).le
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [data,low ε ep] with i h small
    have norm:‖X (p i)‖=|inner ℝ m (X (p i))|:=by
      calc ‖X (p i)‖=‖inner ℝ (X (p i)) m • m‖:=congrArg _ h.1
           _=|inner ℝ m (X (p i))|:=by rw [norm_smul,Real.norm_eq_abs,flat.1,mul_one,real_inner_comm]
    have tiny:=small 0 (mem_closedBall_self rp.le)
    rw [real_inner_smul_right,abs_mul,abs_of_pos (D.marks.positive i),←norm] at tiny
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (D.marks.positive i).le (norm_nonneg _))] using tiny
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_fixed_analytic_low_slope_detached_disk_with_an_escaping_axis_anchor
