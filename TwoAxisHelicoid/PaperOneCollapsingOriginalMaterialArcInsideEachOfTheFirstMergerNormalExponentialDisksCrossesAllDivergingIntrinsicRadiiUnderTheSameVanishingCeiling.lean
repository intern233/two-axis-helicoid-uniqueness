import TwoAxisHelicoid.PaperEveryFirstMergerHasMacroscopicSpiralCoresOfArbitrarilyLargeAbsoluteCompanionHeightWhoseEntireIntrinsicBallStaysInTheEndAndBelowTheCentralCeiling
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperOneTrueCompanionOfEveryOriginalSurfaceHasClosedNoncompactLevelsCuttingItsEndIntoSimplyConnectedRegionsInEveryDirectionOfUnboundedCompanionHeight
import TwoAxisHelicoid.PaperAnyPrescribedTrueEndCompanionHasUnboundedAbsoluteHeightOnMacroscopicSpiralCoresOfFirstMergersWithOneSidedIntrinsicBallsEscapingEveryOriginalCompactum
import TwoAxisHelicoid.PaperOnShrinkingPhysicalScalesAnExteriorThresholdFixedInTheOriginalSurfaceSufficesForTheGlobalEndCompanionPathBudget
import TwoAxisHelicoid.PaperAWholeOriginalPhysicalIntrinsicBallWhoseShortPathsStayInsideAnOpenRegionWithSimplyConnectedComponentsHasInjectiveExponentialCoordinates
import TwoAxisHelicoid.PaperOneSequenceOfTrueFirstMergerSpiralCoresHasGenuineInjectiveExponentialDisksOfDivergentPhysicalRadiusInOneFixedSimplyConnectedCutEndAndUnderAVanishingCentralCeiling
import TwoAxisHelicoid.PaperInACollapsingSpatialWindowAtAnyTrueNonzeroSingularityAnOriginalPathInsideOneSidedIntrinsicBallsCrossesEveryConcentricSphereUpToHalfTheirRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- Inside each growing normal intrinsic disk of the same first merger,
an entire material arc approaches the single spatial point while reaching
every intrinsic radius up to half the disk radius on that same sample. -/
theorem each_first_merger_has_expanding_actual_exponential_disks_with_a_single_arc_collapsing_to_the_same_unit_contact_and_crossing_every_concentric_intrinsic_sphere
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧
      ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃(K:Set s.carrier)(Y R:s.carrier→Fin 3→ℝ),IsCompact K ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∃U:Set s.carrier,IsOpen U ∧ (∀x∈U,IsSimplyConnected (connectedComponentIn U x)) ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S δ:ℕ→ℝ),Tendsto δ (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧
        Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>|inner ℝ (a i • coordinateToEuclidean (Y (p i))) n|) (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<S i ∧ 0<κ i (p i) ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (p i) (S i/a i) ∧
          (∀q:s.carrier,(HasShortPhysicalPath (X i) (p i) q (S i) ∨
              riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i))→
            q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
          ∃z:s.carrier,∃γ:Path (p i) z,
            riemannianEDistOf s.physicalInducedMetric (p i) z=ENNReal.ofReal ((S i/2)/a i) ∧
            (∀t:unitInterval,X i (γ t)∈ball w (δ i) ∧ γ t∈U ∧ inner ℝ (X i (γ t)) n<(S i)⁻¹ ∧
              riemannianEDistOf s.physicalInducedMetric (p i) (γ t)≤ENNReal.ofReal ((S i/2)/a i)) ∧
            ∀b∈Icc (0:ℝ) (S i/2),∃t:unitInterval,riemannianEDistOf s.physicalInducedMetric (p i) (γ t)=ENNReal.ofReal (b/a i) := by
  intro X κ
  obtain ⟨n,sg,cn,w,ws,wl,wu,K,Y,R,kc,law,U,op,sc,all⟩:=one_sequence_of_actual_first_merger_spiral_cores_has_expanding_normal_riemannian_disks_in_a_fixed_cut_end_below_a_vanishing_ceiling D flat normal
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  refine ⟨n,sg,cn,w,ws,wl,wu,K,Y,R,kc,law,U,op,sc,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,C,pos,small,lp,cb,p,S,big,close,high,drift,balls⟩:=all count slope sp
  have roof:∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i)→inner ℝ (X i q-w) n<(S i)⁻¹:=by
    filter_upwards [balls] with i data q near
    rw [inner_sub_left,wl,sub_zero]
    exact (data.2.2.2.2 q (Or.inr near)).2.2
  obtain ⟨δ,smallδ,arcs⟩:=one_actual_path_collapsing_spatially_to_a_nonzero_genuine_singularity_reaches_the_half_radius_inside_every_growing_one_sided_intrinsic_ball s D.marks.positive D.marks.shrinks D.finer nz cn.1 (D.singular w ws) p S (fun i=>(S i)⁻¹) close (balls.mono fun _ h=>h.1) (tendsto_inv_atTop_zero.comp big) roof
  refine ⟨σ,L,C,pos,small,lp,cb,p,S,δ,smallδ,big,close,high,drift,?_⟩
  filter_upwards [balls,arcs] with i data ⟨z,γ,endpoint,inside,hits⟩
  refine ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2,z,γ,endpoint,?_,hits⟩
  intro t
  have less:ENNReal.ofReal ((S i/2)/a i)<ENNReal.ofReal (S i/a i):=(ENNReal.ofReal_lt_ofReal_iff (div_pos data.1 (D.marks.positive i))).mpr ((div_lt_div_iff_of_pos_right (D.marks.positive i)).mpr (half_lt_self data.1))
  have good:=data.2.2.2.2 (γ t) (Or.inr ((inside t).2.trans_lt less))
  exact ⟨(inside t).1,good.1,good.2.2,(inside t).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_first_merger_has_expanding_actual_exponential_disks_with_a_single_arc_collapsing_to_the_same_unit_contact_and_crossing_every_concentric_intrinsic_sphere
