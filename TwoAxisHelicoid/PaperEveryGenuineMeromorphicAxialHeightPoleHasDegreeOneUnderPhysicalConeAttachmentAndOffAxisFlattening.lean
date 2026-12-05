import TwoAxisHelicoid.PaperEverySeparateRealPositiveHeightRayFeedsTheMacroscopicMaterialTransportFromGenuineEquatorialSeeds
import TwoAxisHelicoid.PaperEveryClosedHighSubbranchApartFromTheTrueAxisHasAProperUnivalentTransverseProjectionWithUniformRelativeEquicontinuity
import TwoAxisHelicoid.PaperAMultipleHeightPoleHasAnActualProperHalfPlaneSheetDisjointFromTheEntireMarkedPositiveAxialComponent
import TwoAxisHelicoid.PaperAllDistantLowMaterialSeedsCanMoveByAFixedProjectedFactorWithArbitrarilySmallRelativePunctureMotion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval Manifold ContDiff

/-- On a true axial end with physical cone attachment and off-axis flattening,
the order of an actual meromorphic height pole is exactly minus one. -/
theorem every_genuine_meromorphic_axial_height_pole_has_degree_one_under_physical_cone_attachment_and_off_axis_flattening
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (E:PuncturedComplexEnd M)(atlas:letI:=S;E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(line:∀t:ℝ,t • m∈s.image)
    (ray:ℝ→M)(rc:Continuous ray)(mark:∀t:ℝ,inner ℝ (ray t:E3) m=t)
    (attach:∀κ>0,∃R>0,∀p:M,R≤‖(p:E3)‖→κ*‖(p:E3)‖ ≤ inner ℝ (p:E3) m→
      p∈connectedComponentIn {v:M|(κ/2)*‖(p:E3)‖ < inner ℝ (v:E3) m} (ray (inner ℝ (p:E3) m)))
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let x:=coordinateToEuclidean (s.position p)
      R≤‖x‖→κ≤‖‖x‖⁻¹ • x-inner ℝ (‖x‖⁻¹ • x) m • m‖→‖N x-m‖<ε ∨ ‖N x+m‖<ε)
    (F:ℂ→ℂ)(mer:MeromorphicAt F 0){n:ℕ}(np:0<n)(ord:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    (trueRe:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=inner ℝ (E.coord.symm z:E3) m):n=1:=by
  by_contra bad
  have big:1<n:=by omega
  let h: M→ℝ:=fun p=>inner ℝ (p:E3) m
  have ch:Continuous h:=(continuous_subtype_val:Continuous (Subtype.val:M→E3)).inner continuous_const
  obtain ⟨B,J,bp,loc,ij,proper,law,apart⟩:=a_multiple_physical_height_pole_has_a_proper_noncritical_halfplane_sheet_separate_from_a_whole_positive_material_ray E h ch F mer big ord trueRe ray rc mark
  let P:=concentrationPlaneProjection mu
  have iso:∀v,‖fixedNormalProjection m v‖=‖P v‖:=by
    intro v
    exact (the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu v).1.symm
  have equator:∃δ>0,∃R>0,∀p:M,R≤‖(p:E3)‖→|inner ℝ (‖(p:E3)‖⁻¹ • (p:E3)) m|<δ→
      ‖N p-m‖≤1/2 ∨ ‖N p+m‖≤1/2:=by
    obtain ⟨R,rp,normals⟩:=tilt (1/2) (by norm_num) (1/2) (by norm_num)
    refine ⟨1/2,by norm_num,R,rp,?_⟩
    intro p far low
    let q:=j.symm p
    have eq:coordinateToEuclidean (s.position q)=(p:E3):=(jp q).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
    have nz:0<‖(p:E3)‖:=rp.trans_le far
    have un:‖‖(p:E3)‖⁻¹ • (p:E3)‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz),inv_mul_cancel₀ nz.ne']
    let x:=‖(p:E3)‖⁻¹ • (p:E3)
    have split:(x-inner ℝ x m • m)+inner ℝ x m • m=x:=sub_add_cancel _ _
    have tri:=norm_add_le (x-inner ℝ x m • m) (inner ℝ x m • m)
    rw [split,show ‖x‖=1 from un,norm_smul,Real.norm_eq_abs,mu,mul_one] at tri
    have right:=normals q
    rw [eq] at right
    exact (right far (by change (1/2:ℝ)≤‖x-inner ℝ x m • m‖; change |inner ℝ x m|<1/2 at low;linarith only [low,tri])).imp LT.lt.le LT.lt.le
  obtain ⟨D,bd,_,_,_,modulus⟩:=a_separate_actual_positive_height_branch_has_a_proper_univalent_puncture_avoiding_transverse_projection_with_uniform_relative_modulus s hs j jp normal hS E.coord atlas mu P iso ray attach equator bp J ij proper (fun w hw=>⟨(law w hw).1,(law w hw).2.1,(law w hw).2.2.2⟩) apart
  have move:=all_distant_low_material_seeds_have_a_fixed_relative_projection_displacement_with_arbitrarily_small_relative_puncture_motion s hs j jp normal hS E atlas mu line tilt
  have transport:=a_separate_original_positive_real_height_ray_supplies_all_required_low_material_transport_seeds E mu P iso ray attach bp J (fun w hw=>(law w hw).2.1) apart move
  exact an_extra_proper_upper_height_branch_is_impossible_under_actual_relative_puncture_transport E h F mer ord trueRe (fun p=>P (p:E3)) J bp bd loc (proper D bd) (fun w hw=>⟨(law w hw).1,(law w hw).2.1,(law w hw).2.2.1⟩) modulus transport
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_meromorphic_axial_height_pole_has_degree_one_under_physical_cone_attachment_and_off_axis_flattening
