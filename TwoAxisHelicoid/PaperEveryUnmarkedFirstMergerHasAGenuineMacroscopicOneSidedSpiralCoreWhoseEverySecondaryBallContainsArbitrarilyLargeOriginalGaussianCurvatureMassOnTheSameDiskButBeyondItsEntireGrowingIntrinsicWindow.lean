import TwoAxisHelicoid.PaperEachShrinkingBallAtAResolvingFirstMergerCoreHasOneGenuineBoundedMaterialDiskContainingArbitrarilyLargePositiveCurvatureMassEntirelyOutsideTheCoresGrowingIntrinsicWindow
import TwoAxisHelicoid.PaperAnyDivergingOriginalCurvatureCoreWithAGrowingOneSidedWindowHasAnIntermediateScaleResolvingItsPrimaryMarkErrorAndTheWindowCeilingOnItsOriginalFilter
import TwoAxisHelicoid.PaperOneSequenceOfActualMacroscopicFirstMergerSpiralCoresHasDivergentCurvatureAndAbsoluteCompanionHeightAndExpandingOneSidedRiemannianBallsEscapingAllOriginalCompactSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace Complex Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem each_first_merger_has_a_genuine_one_sided_macroscopic_spiral_core_for_which_every_resolving_secondary_ball_contains_arbitrarily_large_original_curvature_mass_in_the_same_cut_disk_entirely_above_and_outside_the_growing_intrinsic_window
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
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S:ℕ→ℝ),Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧
        Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>|inner ℝ (a i • coordinateToEuclidean (Y (p i))) n|) (D.l:Filter ℕ) atTop ∧
        (∀ᶠ i in (D.l:Filter ℕ),0<S i ∧ 0<κ i (p i) ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          ∀q:s.carrier,(HasShortPhysicalPath (X i) (p i) q (S i) ∨
              riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i))→
            S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
        (∃r:ℕ→ℝ,(∀i,0<r i) ∧ Tendsto r (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>a i/r i) (D.l:Filter ℕ) (𝓝 0) ∧
          Tendsto (fun i=>r i*κ i (p i)) (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>dist (X i (p i)) w/r i) (D.l:Filter ℕ) (𝓝 0) ∧
          Tendsto (fun i=>(S i)⁻¹/r i) (D.l:Filter ℕ) (𝓝 0)) ∧
        ∃A>0,∃e>0,∃ε>0,∀r:ℕ→ℝ,(∀i,0<r i)→Tendsto r (D.l:Filter ℕ) (𝓝 0) →
          Tendsto (fun i=>r i*κ i (p i)) (D.l:Filter ℕ) atTop → Tendsto (fun i=>dist (X i (p i)) w/r i) (D.l:Filter ℕ) (𝓝 0) →
          Tendsto (fun i=>(S i)⁻¹/r i) (D.l:Filter ℕ) (𝓝 0) →
          HasConfinedEscapingPositiveCurvatureBalls s a D.l n p S r A e ε ∧
          ∀R>0,∀H:ℝ,∀ᶠ i in (D.l:Filter ℕ),∃T∈Ioo (4*(R*r i)) (5*(R*r i)),
            let V:=connectedComponentIn ((X i) ⁻¹' ball (X i (p i)) T) (p i)
            p i∈V ∧ ThinSlabVerticalDisk s.carrier (fun z=>a i • s.position z-a i • s.position (p i)) V (T/2) 2 ∧
            ∃W⊆V,IsCompact W ∧ (∀z∈W,(∃β:Path (p i) z,∀u:unitInterval,β u∈V ∧ dist (X i (β u)) (X i (p i))<R*r i) ∧
              0 < inner ℝ n (X i z-X i (p i)) ∧ (S i)⁻¹ < inner ℝ (X i z) n ∧ ¬HasShortPhysicalPath (X i) (p i) z (S i) ∧
              ENNReal.ofReal (S i/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) z) ∧
            H≤∫ z in W,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea:=by
  intro X κ
  obtain ⟨n,ns,fn,w,ws,wl,wu,K,Y,J,kc,law,cores⟩:=one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls D flat normal
  have nz:w≠0:=norm_ne_zero_iff.mp (wu.trans_ne one_ne_zero)
  obtain ⟨A,Ap,raw⟩:= at_every_intermediate_magnification_resolving_the_height_ceiling_of_a_first_merger_core_there_are_uniformly_curved_marks_and_spatially_confined_positive_mass_balls_outside_its_entire_true_intrinsic_window_on_every_compact_positive_interval_of_radii
  obtain ⟨e,ep,ε,εp,all⟩:=raw D nz wl fn normal
  refine ⟨n,ns,fn,w,ws,wl,wu,K,Y,J,kc,law,?_⟩
  intro M count slope slopepos
  obtain ⟨σ,L,C,σp,σs,Lp,Cb,p,S,grow,ow,curv,comp,windows⟩:=cores count slope slopepos
  have az:=D.marks.shrinks.mono_left D.finer
  have scales:=each_diverging_material_core_with_an_expanding_intrinsic_window_has_a_shrinking_intermediate_scale_resolving_its_mark_error_its_physical_dilation_and_its_reciprocal_window_ceiling D.finer D.marks.positive az ow grow curv
  refine ⟨σ,L,C,σp,σs,Lp,Cb,p,S,grow,ow,curv,comp,windows,scales,A,Ap,e,ep,ε,εp,?_⟩
  intro r rp rz big mark ceil
  have answer:=all p S r rp rz ow big mark ceil (windows.mono (fun _ h q short=>(h.2.2.2 q short).2))
  exact ⟨answer,in_every_prescribed_secondary_ball_about_a_resolving_core_one_true_original_sphere_cut_disk_contains_arbitrarily_large_positive_curvature_mass_strictly_above_and_outside_its_designated_growing_intrinsic_window D.marks.positive az rp rz nz Ap ep answer ow⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_first_merger_has_a_genuine_one_sided_macroscopic_spiral_core_for_which_every_resolving_secondary_ball_contains_arbitrarily_large_original_curvature_mass_in_the_same_cut_disk_entirely_above_and_outside_the_growing_intrinsic_window
