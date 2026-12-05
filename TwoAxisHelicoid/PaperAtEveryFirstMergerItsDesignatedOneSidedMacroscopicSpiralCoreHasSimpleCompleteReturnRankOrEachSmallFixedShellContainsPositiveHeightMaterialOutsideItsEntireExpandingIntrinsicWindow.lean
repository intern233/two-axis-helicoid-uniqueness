import TwoAxisHelicoid.PaperEveryGenuineSpiralColumnOfRankGreaterThanOneForcesBothPositiveAndNegativeProportionalHeightExcursionsInEachSmallPrescribedSphericalShellOfTheSameOriginalMaterialDisk
import TwoAxisHelicoid.PaperOneSequenceOfActualMacroscopicFirstMergerSpiralCoresHasDivergentCurvatureAndAbsoluteCompanionHeightAndExpandingOneSidedRiemannianBallsEscapingAllOriginalCompactSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology RealInnerProductSpace ENNReal
theorem every_genuine_first_merger_has_a_real_one_sided_macroscopic_spiral_core_whose_complete_column_rank_is_one_or_each_prescribed_small_outer_shell_contains_positive_height_material_in_its_same_disk_beyond_its_entire_expanding_physical_intrinsic_ball
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃n:E3,(n=m ∨ n= -m) ∧ ∃fn:IsFlatBlowdownPlane D.atlas n 0,∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃(d e:ℝ)(j:ℕ),0<d ∧ (e=1 ∨ e= -1) ∧ Odd j ∧ (∀r∈Ioc (0:ℝ) d,HasBasedMaterialMonodromyAtRealRay s ν a D.l w fn.1 r e j) ∧
      ∀{M:ℕ},24≤M → ∀slope>0,∃σ L C:ℝ,0<σ ∧ σ ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S:ℕ→ℝ),Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        (∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ)) ∧
        (j=1 ∨ ∀ρ∈Ioc (0:ℝ) d,∀ᶠ i in (D.l:Filter ℕ),∃T∈Ioo (4*(1/32:ℝ)) (5*(1/32:ℝ)),
        let V:=connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) T) (p i)
        p i∈V ∧ ThinSlabVerticalDisk s.carrier (fun q=>a i • s.position q-a i • s.position (p i)) V (T/2) 2 ∧
        ∃q∈V,dist (X i q) w∈Ioo (7*ρ/4) (15*ρ/8) ∧ otherHalfLemmaBHMax ρ/8 < inner ℝ (X i q) n ∧
          ¬HasShortPhysicalPath (X i) (p i) q (S i) ∧ ENNReal.ofReal (S i/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) q):=by
  intro X κ
  obtain ⟨n,ns,fn,w,ws,wl,wu,_,_,_,_,_,cores⟩:=one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls D flat normal
  have wn:w≠0:=norm_ne_zero_iff.mp (wu.trans_ne one_ne_zero)
  obtain ⟨b,d,e,j,bp,_,dp,sg,odd,owner,both⟩:=at_every_genuine_nonzero_spiral_column_either_the_actual_material_return_rank_is_one_or_every_prescribed_small_spherical_shell_contains_material_with_both_signs_of_proportional_height_in_the_same_near_core_disk s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside wn ws wl fn (by norm_num:0<(1/32:ℝ)) (by rw [wu];norm_num)
  refine ⟨n,ns,fn,w,ws,wl,wu,d,e,j,dp,sg,odd,owner,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,C,σp,σs,Lp,Cb,p,S,grow,atw,curv,_,raw⟩:=cores count slope sp
  refine ⟨σ,L,C,σp,σs,Lp,Cb,p,S,grow,atw,curv,?_,?_⟩
  · filter_upwards [raw] with i h;exact h.2.2.1
  rcases both with sj|cases
  · exact Or.inl sj
  right
  intro ρ hr
  have cap:0<otherHalfLemmaBHMax ρ/8:=div_pos (otherHalfLemmaBHMax_pos hr.1) (by norm_num)
  have thin:Tendsto (fun i=>(S i)⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  filter_upwards [cases ρ hr,raw,atw.eventually (ball_mem_nhds w bp),thin.eventually_lt_const cap] with i hits half center ceiling
  obtain ⟨T,Tm,pin,disk,_,sides⟩:=hits.2 (p i) (mem_ball.mp center)
  obtain ⟨q,qv,rad,high⟩:=sides 1 (Or.inl rfl)
  rw [one_mul,sub_zero] at high
  have bad:¬(HasShortPhysicalPath (X i) (p i) q (S i) ∨ riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i)):=by
    intro path
    exact ((half.2.2.2 q path).2.trans ceiling).not_gt high
  exact ⟨T,Tm,pin,disk,q,qv,rad,high,fun h=>bad (Or.inl h),le_of_not_gt (fun h=>bad (Or.inr h))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_first_merger_has_a_real_one_sided_macroscopic_spiral_core_whose_complete_column_rank_is_one_or_each_prescribed_small_outer_shell_contains_positive_height_material_in_its_same_disk_beyond_its_entire_expanding_physical_intrinsic_ball
