import TwoAxisHelicoid.PaperContinuousFamiliesOfTrueOutwardRadialStepsAdmittingOneUniformRadiusIncrementRealizeEveryFiniteClosedPhysicalRadialRectangleWithAllPointwiseMaterialLaws
import TwoAxisHelicoid.PaperAChangeOfNonzeroOriginalSpatialScalePreservesAllTrueMaterialProjectionChartRegionsOfOneFixedPhysicalPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A fixed reference plane throughout the finite rectangle. All intermediate
frame comparisons are with independently sampled true planes of the original
surface. The permitted aperture and height cone do not depend on the radius
ratio or the number of angular turns. -/
theorem every_original_material_unit_row_in_one_fixed_frame_tracking_all_sampled_planes_across_a_finite_physical_annulus_extends_to_a_single_joint_material_graph_over_the_entire_radial_rectangle
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {T:Type*}[TopologicalSpace T]:
    let X:=coordinateToEuclidean ∘ s.position
    ∃d>0,d≤1/64 ∧ ∀ε∈Ioc (0:ℝ) (d/64),∃δ>0,∀a∈Ioo (0:ℝ) δ,∀m:E3,∀mu:‖m‖=1,∀R>1,
      (∀r∈Icc (1:ℝ) R,‖u (a/r)-m‖≤ε ∨ ‖u (a/r)+m‖≤ε) →
      ∀base:C(T,s.carrier),∀ray:C(T,ℂ),(∀y,‖ray y‖=1) →
      let Y:=fun p:s.carrier=>a • X p
      let P:=concentrationPlaneProjection mu
      let H:=fun p:s.carrier=>inner ℝ (Y p) m
      (∀y,P (Y (base y))=ray y ∧ |H (base y)|≤8*ε) →
      ∃F:C(ℝ×T,s.carrier),(∀y,F (1,y)=base y) ∧ ∀r∈Icc (1:ℝ) R,∀y,
        P (Y (F (r,y)))=r • ray y ∧ |H (F (r,y))|≤8*ε*r ∧
          F (r,y)∈OriginalProjectionChartRegion (P ∘ Y) := by
  intro X
  obtain ⟨d,dp,ds,short⟩:=every_original_material_row_in_a_fixed_frame_close_to_the_genuine_sampled_plane_extends_jointly_by_each_small_radial_increment_while_preserving_its_signed_angular_cone_and_physical_projection (T:=T) s normal choice
  refine ⟨d,dp,ds,?_⟩
  intro ε eb
  obtain ⟨δ,δp,advance⟩:=short ε eb
  refine ⟨δ,δp,?_⟩
  intro a ab m mu R rp tracking base ray radial Y P H seed
  let A:=fun (r:ℝ)(y:T)(p:s.carrier)=>P (Y p)=r • ray y ∧ |H p|≤8*ε*r ∧ p∈OriginalProjectionChartRegion (P ∘ Y)
  have left:1∈Icc (1:ℝ) R:=⟨le_rfl,rp.le⟩
  have first:=tracking 1 left
  rw [div_one] at first
  obtain ⟨G,g0,law⟩:=advance a ab m mu first base ray radial seed 1 ⟨le_rfl,by linarith⟩
  have origin(y:T):A 1 y (base y):=by
    obtain ⟨_,reg,_,_⟩:=law 0 y
    rw [g0] at reg
    exact ⟨by simpa only [one_smul] using (seed y).1,by simpa only [mul_one] using (seed y).2,reg⟩
  apply uniform_short_continuous_advances_of_every_admissible_material_row_fill_the_entire_finite_physical_radial_rectangle A rp (show 0<d/2 by positivity) base origin
  intro c cw e ew near row initial
  have cp:0<c:=zero_lt_one.trans_le cw.1
  let b:=a/c
  have bb:b∈Ioo (0:ℝ) δ:=⟨div_pos ab.1 cp,(div_le_self ab.1.le cw.1).trans_lt ab.2⟩
  let V:=fun p:s.carrier=>b • X p
  have space(p:s.carrier):Y p=c • V p:=by
    change a • X p=c • ((a/c) • X p)
    rw [smul_smul,mul_div_cancel₀ _ cp.ne']
  have proj(p:s.carrier):P (Y p)=c • P (V p):=by rw [space,map_smul]
  have height(p:s.carrier):H p=c*inner ℝ (V p) m:=by dsimp only [H];rw [space,real_inner_smul_left]
  have seeds(y:T):P (V (row y))=ray y ∧ |inner ℝ (V (row y)) m|≤8*ε:=by
    obtain ⟨planar,h,_⟩:=initial y
    rw [proj] at planar
    rw [height,abs_mul,abs_of_pos cp] at h
    exact ⟨(smul_right_injective _ cp.ne') planar,(le_of_mul_le_mul_left (h.trans_eq (mul_comm _ c)) cp)⟩
  let k:=e/c
  have k1:1≤k:=(one_le_div cp).mpr ew.1.le
  have upper:k≤1+d/2:=by
    apply (div_le_iff₀ cp).2
    have gain:=mul_le_mul_of_nonneg_left cw.1 (show 0≤d/2 by positivity)
    nlinarith only [near,gain]
  obtain ⟨G,g0,law⟩:=advance b bb m mu (tracking c cw) row ray radial seeds k ⟨k1,upper⟩
  refine ⟨G,g0,?_⟩
  intro t y
  let p:=G (t,y)
  let rad:=1+(t:ℝ)*(k-1)
  have factor:c*rad=c+(t:ℝ)*(e-c):=by dsimp [rad,k];field_simp
  obtain ⟨pr,reg,_,hh⟩:=law t y
  change P (V p)=rad • ray y at pr
  change |inner ℝ (V p) m|≤8*ε*rad at hh
  change A (c+(t:ℝ)*(e-c)) y p
  refine ⟨?_,?_,a_nonzero_spatial_dilation_preserves_actual_original_projection_chart_regularity (P ∘ V) (P ∘ Y) cp.ne' proj reg⟩
  · rw [proj,pr,smul_smul,factor]
  · rw [height,abs_mul,abs_of_pos cp,←factor]
    nlinarith only [mul_le_mul_of_nonneg_left hh cp.le]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_unit_row_in_one_fixed_frame_tracking_all_sampled_planes_across_a_finite_physical_annulus_extends_to_a_single_joint_material_graph_over_the_entire_radial_rectangle
