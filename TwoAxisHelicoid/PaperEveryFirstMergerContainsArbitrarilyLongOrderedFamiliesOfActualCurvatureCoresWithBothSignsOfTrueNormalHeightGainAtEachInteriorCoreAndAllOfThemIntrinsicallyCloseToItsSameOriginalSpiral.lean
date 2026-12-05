import TwoAxisHelicoid.PaperInsideEachFirstMergerOneCollapsingTrueMaterialArcHasCurvatureCoresWithDivergentWidthTimesCurvatureInEveryShrinkingIntrinsicRadialIntervalAcrossTheSameExpandingOneSidedNormalDisk
import TwoAxisHelicoid.PaperRefiningMaterialRadialRowsInOneCollapsingSpatialBallSupportAnyFiniteNumberOfMutuallySeparatedControlledCurvatureCoresAllAtVanishingIntrinsicDistanceFromTheSameOriginalSeed
import TwoAxisHelicoid.PaperAllFiniteFamiliesOfControlledCoresConcentratingAtOneNonzeroFlatSingularityCanBeOrderedByOriginalNormalHeightWithAllPositiveAdjacentAndNonadjacentGainsDominatingBothCurvatureLengths
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every finite length occurs. In length three the middle original core
has a lower and a higher core, with both true height gaps diverging in
the common middle core's own curvature units. All marks occur in the
same original one-sided exponential disk and approach its spiral seed
in true intrinsic distance. -/
theorem every_first_merger_has_arbitrarily_long_height_ordered_families_of_actual_cores_with_supra_curvature_scale_gains_on_both_sides_of_each_interior_core:
    ∃A>0,∃γ>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃U:Set s.carrier,IsOpen U ∧ (∀x∈U,IsSimplyConnected (connectedComponentIn U x)) ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∃(p:ℕ→s.carrier)(S e:ℕ→ℝ),Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto S (D.l:Filter ℕ) atTop ∧
        Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop ∧
        ∀N:ℕ,∃(G:ℕ→Fin N→s.carrier)(K:ℕ→ℝ),Tendsto K (D.l:Filter ℕ) atTop ∧
        ∀ᶠ i in (D.l:Filter ℕ),0<S i ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (C/κ i (p i)) L M σ) ∧
          IsNormalIntrinsicBall s.physicalInducedMetric (p i) (S i/a i) ∧
          (∀q:s.carrier,d i (p i) q<S i→q∈U ∧ S i < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<(S i)⁻¹) ∧
          IsOrderedOriginalCurvatureCoreFamily s (a i) A γ (e i) (K i) (p i) w n (G i) := by
  obtain ⟨A,Ap,base⟩:=every_first_merger_has_a_single_collapsing_material_arc_with_divergent_width_times_curvature_in_every_shrinking_radial_interval_of_its_same_one_sided_normal_disk
  obtain ⟨γ,gp,order⟩:=any_finite_family_of_mutually_separated_controlled_cores_at_a_nonzero_flat_singularity_admits_an_order_with_positive_true_height_gains_dominating_both_curvature_lengths
  refine ⟨A+1,by linarith,γ,gp,?_⟩
  intro s core a D m flat ν normal X κ d
  obtain ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,all⟩:=base D flat normal
  refine ⟨n,sg,cn,w,ws,wl,wu,U,op,sc,?_⟩
  intro M count slope positive
  obtain ⟨σ,L,C,sp,sm,lp,cl,p,S,e,W,G,ez,wz,sgrow,gg,pw,pc,info⟩:=all count slope positive
  have rows:∀ᶠ i in (D.l:Filter ℕ),0<e i ∧ ∀b≥0,b+W i≤1→∃q:s.carrier,|d i (p i) q-b|≤W i+A*e i ∧ dist (X i q) w≤A*e i ∧ G i<e i*κ i q:=by
    filter_upwards [info,sgrow.eventually_ge_atTop 2] with i data big
    refine ⟨data.1,?_⟩
    intro b bp left
    obtain ⟨_,path,_,_,get⟩:=data.2.2.2.2.2.2
    obtain ⟨t,q,br,_,err,loc,high,_⟩:=get b bp (by linarith only [big,left])
    change d i (p i) (path t)∈Icc b (b+W i) at br
    change |d i (p i) q-d i (p i) (path t)|≤A*e i at err
    refine ⟨q,abs_le.mpr ⟨?_,?_⟩,loc,high⟩
    · linarith only [br.1,(abs_le.mp err).1,data.2.1]
    · linarith only [br.2,(abs_le.mp err).2]
  refine ⟨σ,L,C,sp,sm,lp,cl,p,S,e,ez,sgrow,pw,pc,?_⟩
  intro N
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  obtain ⟨F,K,grow,out⟩:=a_refining_family_of_material_rows_in_one_collapsing_spatial_ball_has_any_finite_number_of_mutually_separated_controlled_curvature_cores_intrinsically_close_to_its_original_seed s D.finer wu D.marks.positive (D.marks.shrinks.mono_left D.finer) ez wz gg rows N
  obtain ⟨Fo,sorted⟩:=order D F nz wl cn normal ez grow out
  refine ⟨Fo,K,grow,?_⟩
  filter_upwards [info,sorted] with i original ordered
  exact ⟨original.2.2.1,original.2.2.2.1,original.2.2.2.2.1,original.2.2.2.2.2.1,ordered⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_arbitrarily_long_height_ordered_families_of_actual_cores_with_supra_curvature_scale_gains_on_both_sides_of_each_interior_core
