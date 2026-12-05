import TwoAxisHelicoid.PaperAnExactShrinkingSpatialBallOnTheSameFilterCarriesDivergentCompactCurvatureMassConnectedToItsMarkedCenterEntirelyBeyondTheGrowingIntrinsicDisk
import TwoAxisHelicoid.PaperEveryActualFirstMergerHasExpandingOneSidedNormalDisksWhoseShrinkingConcentricMaterialDisksCarryBothDivergingCurvatureMassAndDivergingAreaInTheFixedCenterCurvatureUnits
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem in_every_actual_first_merger_two_disjoint_original_material_regions_in_the_same_shrinking_ball_of_an_exact_unit_curvature_mark_both_carry_diverging_mass_one_in_a_shrinking_concentric_disk_and_the_other_joined_there_to_the_mark_but_beyond_its_entire_growing_normal_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    let mass:=fun B:Set s.carrier=>∫ z in B,-2*surfaceGaussianCurvature g z ∂μ
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p:ℕ→s.carrier)(G d r:ℕ→ℝ)(K:ℕ→Set s.carrier),
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (z:s.carrier)=>c i • (X i z-o i)
    let V:=fun i=>{z:s.carrier|riemannianEDistOf g (p i) z<ENNReal.ofReal ((d i/c i)/a i)}
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧ Tendsto G (D.l:Filter ℕ) atTop ∧
    (∀i,0<d i ∧ 0<r i) ∧ Tendsto d (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto r (D.l:Filter ℕ) (𝓝 0) ∧
    (∀ᶠ i in (D.l:Filter ℕ),0<c i ∧ (G i)⁻¹≤(d i)^2 ∧ d i<G i ∧
      IsNormalIntrinsicBall g (p i) ((G i/c i)/a i) ∧
      (∀z:s.carrier,riemannianEDistOf g (p i) z<ENNReal.ofReal ((G i/c i)/a i)→inner ℝ (Z i z) n<(G i)⁻¹) ∧
      IsCompact (K i) ∧ Disjoint (V i) (K i) ∧
      (∀z∈V i,‖Z i z‖<r i) ∧ (∀z∈K i,JoinedIn ((Z i) ⁻¹' ball 0 (r i)) (p i) z ∧
        (G i)⁻¹< inner ℝ (Z i z) n ∧ ENNReal.ofReal ((G i/c i)/a i)≤riemannianEDistOf g (p i) z)) ∧
    Tendsto (fun i=>mass (V i)) (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>mass (K i)) (D.l:Filter ℕ) atTop ∧
    Tendsto (fun i=>μ.real (V i)/((1/c i)/a i)^2) (D.l:Filter ℕ) atTop:=by
  intro X κ g μ mass
  obtain ⟨n,sg,fn,w,ws,wh,wu,p,_,_,_,_,_,ow,cg,hit,_,_,_,_,_,G,d,gg,dp,dz,window,innerMass,area⟩:=every_first_merger_forces_a_true_expanding_normal_disk_in_its_fixed_center_curvature_units_with_a_vanishing_ceiling_and_a_shrinking_concentric_disk_carrying_unbounded_area_and_curvature_mass D flat normal
  let c:=fun i=>κ i (p i)
  let Z:=fun i (z:s.carrier)=>c i • (X i z-X i (p i))
  let P:=fun i (z:s.carrier)=>(G i)⁻¹< inner ℝ (Z i z) n ∧ ENNReal.ofReal ((G i/c i)/a i)≤riemannianEDistOf g (p i) z
  have nz:w≠0:=norm_ne_zero_iff.mp (wu.trans_ne one_ne_zero)
  have all:=a_vanishing_spatial_ceiling_on_an_expanding_original_intrinsic_disk_centered_at_a_genuine_moving_secondary_concentration_forces_unbounded_curvature_mass_outside_the_entire_disk_but_joined_to_its_center_in_every_small_spatial_ball D nz wh fn normal p c G cg gg ow hit (window.mono (fun i H=>H.2.2))
  obtain ⟨r,K,rp,rz,compact,outerMass⟩:=a_single_shrinking_spatial_ball_about_the_same_moving_mark_contains_compact_material_mass_tending_to_infinity_whose_marks_are_all_joined_to_the_center_there_and_stay_outside_the_growing_intrinsic_disk s D.l D.finer Z p P all
  have shrink:Tendsto (fun i=>d i+r i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [add_zero] using dz.add rz
  refine ⟨n,sg,fn,w,ws,wh,wu,p,G,d,fun i=>d i+r i,K,ow,cg,gg,fun i=>⟨dp i,add_pos (dp i) (rp i)⟩,dz,shrink,?_,innerMass,outerMass,area⟩
  filter_upwards [window,compact,cg.eventually_gt_atTop 0,gg.eventually_gt_atTop 1,dz.eventually_lt_const zero_lt_one] with i roof ck pc big tiny
  have pos:0<c i:=pc
  have ap:=D.marks.positive i
  have dg:d i<G i:=tiny.trans big
  have rad:(d i/c i)/a i≤(G i/c i)/a i:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right dg.le pos.le) ap.le
  refine ⟨pc,roof.1,dg,roof.2.1,roof.2.2,ck.1,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro z inside outside
    exact (ck.2 z outside).2.2.not_gt (inside.trans_le (ENNReal.ofReal_le_ofReal rad))
  · intro z inside
    have dr:0≤(d i/c i)/a i:=(div_pos (div_pos (dp i) pos) ap).le
    have rbound:=ambient_distance_le_marked_intrinsic_radius s.physicalInducedMetric s.smooth (fun _ _ _=>rfl) dr inside.le
    change ‖c i • (a i • coordinateToEuclidean (s.position z)-a i • coordinateToEuclidean (s.position (p i)))‖ < d i+r i
    rw [norm_smul,Real.norm_of_nonneg pos.le,←dist_eq_norm,dist_smul₀,Real.norm_of_nonneg ap.le,dist_comm]
    have v:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rbound ap.le) pos.le
    have eq:c i*(a i*((d i/c i)/a i))=d i:=by field_simp
    linarith only [v,eq,rp i]
  · intro z hz
    obtain ⟨joined,up,far⟩:=ck.2 z hz
    exact ⟨joined.mono (fun v hv=>ball_subset_ball (show r i≤d i+r i by linarith only [dp i]) hv),up,far⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_actual_first_merger_two_disjoint_original_material_regions_in_the_same_shrinking_ball_of_an_exact_unit_curvature_mark_both_carry_diverging_mass_one_in_a_shrinking_concentric_disk_and_the_other_joined_there_to_the_mark_but_beyond_its_entire_growing_normal_disk
