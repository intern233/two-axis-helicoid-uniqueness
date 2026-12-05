import TwoAxisHelicoid.PaperAnyDivergingSequenceOfCurvatureCoresWithGrowingIntrinsicControlAtANonzeroOriginalSpatialLimitHasAnEntireEmbeddedPointedPlaneWithExactMaterialCurvatureOnThePrescribedUltrafilter
import TwoAxisHelicoid.PaperTheSameChosenCurvatureCoresWithGrowingIntrinsicControlCarryOppositeMacroscopicOriginalSpiralsOfEveryFiniteTurnCountAndArbitrarilySmallSlopeOnThePrescribedFilter
import TwoAxisHelicoid.PaperOneSequenceOfGenuineFirstMergerSpiralCoresWithGrowingOneSidedIntrinsicBallsHasAGlobalEquatorialCurvatureConeAfterZoomingAndForcesBothSignedHeightProductsForAnyAntipodalCurvatureEnds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A single sequence of actual first-merger cores simultaneously supports an entire
embedded curvature-normalized limit on the original filter, arbitrarily many
macroscopic interleaved turns at arbitrarily small slope, and diverging one-sided
intrinsic balls. No new subsequence changes the chosen macroscopic contact. -/
theorem every_first_merger_has_one_embedded_pointed_plane_on_its_original_filter_with_all_macroscopic_turn_counts_exact_principal_curvature_and_growing_one_sided_balls
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (w:s.carrier)=>a i • X w
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃z∈D.P,inner ℝ z n=0 ∧ ‖z‖=1 ∧
    ∃(q:ℕ→s.carrier)(c S:ℕ→ℝ),(∀i,0<c i) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
      Tendsto (fun i=>W i (q i)) (D.l:Filter ℕ) (𝓝 z) ∧ Tendsto S (D.l:Filter ℕ) atTop ∧
      (∀ᶠ i in (D.l:Filter ℕ),κ i (q i)=c i ∧
        ∀v:s.carrier,HasShortPhysicalPath (W i) (q i) v (S i/2) →
          S i<‖X v‖ ∧ inner ℝ (W i v) n<(S i)⁻¹) ∧
      (∀{j:ℕ},24≤j→∀η>0,∃σ L C U:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧ 0<U ∧
        ∀ᶠ i in (D.l:Filter ℕ),∃pair:OppositelyOrientedOriginalInterleavingSheets s N (a i) (q i) (C/c i) L j σ,
          HasShortPhysicalPath (W i) (q i) pair.anchor (U/c i)) ∧
      let b:=fun i=>a i*c i
      let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
      let μ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
      (∀T>0,∀ᶠ i in (D.l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→μ i w≤2) ∧
      ∃(F:ℂ→E3)(A:CenteredOriginalPlaneCharts s q b D.l F),Topology.IsClosedEmbedding F ∧
        range F=materialSetTrace D.l (fun i=>range (Z i)) ∧ F 0=0 ∧
        TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (D.l:Filter ℕ) ∧
        chartCurvatureScale (A.disk 0).position 0=1 ∧ ∀(u:ℂ)(v:ℕ→s.carrier),
          Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 (F u)) →
            Tendsto (fun i=>μ i (v i)) (D.l:Filter ℕ) (𝓝 (chartCurvatureScale (A.disk u).position 0)):=by
  intro X W κ
  obtain ⟨n,sign,plane,z,sz,lev,unit,_,_,_,_,_,all⟩:=one_sequence_of_genuine_first_merger_spiral_cores_has_divergent_curvature_and_absolute_companion_height_and_growing_one_sided_original_riemannian_balls D flat normal
  obtain ⟨_,_,_,_,_,_,_,p,S,big,pz,high,_,info⟩:=all (M:=24) le_rfl 1 zero_lt_one
  have prop(i:ℕ):IsProperMap (W i):=(Homeomorph.smulOfNeZero (a i) (D.marks.positive i).ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  have cont(i:ℕ):Continuous (κ i):=by
    have eq:κ i=fun w=>surfaceCurvatureScale s.position w/a i:=by
      funext w
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 w
    rw [eq];exact (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const _
  obtain ⟨q,c,e,cp,cg,ez,moved,ctrl⟩:=any_diverging_sequence_of_original_curvature_marks_has_cores_with_growing_own_scale_intrinsic_control_within_vanishing_true_physical_path_length_on_the_same_filter W prop κ cont p high
  have qz:Tendsto (fun i=>W i (q i)) (D.l:Filter ℕ) (𝓝 z):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [moved,ez.eventually_lt_const (half_pos ep),Metric.tendsto_nhds.mp pz (ε/2) (half_pos ep)] with i move tiny near
    change dist (W i (p i)) z<ε/2 at near
    exact (dist_triangle _ (W i (p i)) _).trans_lt (by linarith only [move.2.2.dist_le,tiny,near])
  have same:∀ᶠ i in (D.l:Filter ℕ),κ i (q i)=c i:=moved.mono fun _ h=>h.1
  have shr:=D.marks.shrinks.mono_left D.finer
  have nz:z≠0:=norm_ne_zero_iff.mp (by rw [unit];norm_num)
  refine ⟨n,sign,plane,z,sz,lev,unit,q,c,S,cp,cg,qz,big,?_,?_,?_⟩
  · filter_upwards [moved,info,ez.eventually_lt_const zero_lt_one,big.eventually_ge_atTop 2] with i move raw a1 s2
    refine ⟨move.1,?_⟩
    intro v route
    have st:HasShortPhysicalPath (W i) (p i) (q i) (S i/2):=move.2.2.mono (by linarith)
    have allPath:=st.trans_double route
    rw [show 2*(S i/2)=S i by ring] at allPath
    exact raw.2.2.2 v (Or.inl allPath)
  · exact all_prescribed_turn_counts_and_slopes_are_realized_by_oppositely_oriented_macroscopic_original_spirals_at_the_same_growing_control_cores s D.marks.positive cp shr cg q nz normal qz same ctrl
  · exact any_prescribed_diverging_sequence_of_curvature_cores_with_growing_intrinsic_control_has_a_true_embedded_pointed_plane_with_exact_principal_curvature_on_its_original_filter s D.l D.marks.positive cp shr cg q nz qz same ctrl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_one_embedded_pointed_plane_on_its_original_filter_with_all_macroscopic_turn_counts_exact_principal_curvature_and_growing_one_sided_balls

