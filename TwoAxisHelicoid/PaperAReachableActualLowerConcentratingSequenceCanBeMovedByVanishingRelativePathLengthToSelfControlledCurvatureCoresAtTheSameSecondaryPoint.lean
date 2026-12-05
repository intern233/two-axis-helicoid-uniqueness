import TwoAxisHelicoid.PaperDivergingOriginalCurvatureMarksCanBeMovedByVanishingTrueMaterialLengthToCoresWithDivergingSelfNormalizedIntrinsicControlOnExactlyTheSameFilter
import TwoAxisHelicoid.PaperEveryNonemptySecondarySingularSetAtAnExactUpperVariationalCoreScaleContainsOneLowerSingularityApproachableWithinEveryPrescribedDivergingNormalizedTruePathBudget
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Curvature point picking preserves the secondary spatial limit and
costs vanishing true material length in those same secondary units.
All fixed intrinsic windows of the new marks have own-curvature control. -/
theorem every_actual_sequence_at_a_secondary_concentration_can_be_moved_by_vanishing_normalized_true_path_cost_to_curvature_cores_with_growing_self_control_in_the_same_frame
    (s:PaperSurface){l:Filter ℕ}{a c:ℕ→ℝ}(ap:∀i,0<a i)(grow:Tendsto c l atTop)(o:ℕ→E3)(q:ℕ→s.carrier){x:E3}:
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    Tendsto (fun i=>Z i (q i)) l (𝓝 x)→Tendsto (fun i=>(c i)⁻¹*κ i (q i)) l atTop→
    ∃(r:ℕ→s.carrier)(e:ℕ→ℝ),Tendsto e l (𝓝 0) ∧ Tendsto (fun i=>Z i (r i)) l (𝓝 x) ∧
      Tendsto (fun i=>(c i)⁻¹*κ i (r i)) l atTop ∧
      (∀ᶠ i in l,HasShortPhysicalPath (X i) (q i) (r i) (e i/c i)) ∧
      ∀K>0,∀ᶠ i in l,∀u:s.carrier,HasShortPhysicalPath (X i) (r i) u (K/κ i (r i))→κ i u≤2*κ i (r i) := by
  intro X Z κ near hot
  let b:=fun i=>max 1 (c i)
  have bp(i:ℕ):0<b i:=zero_lt_one.trans_le (le_max_left _ _)
  have eq:∀ᶠ i in l,b i=c i:=(grow.eventually_ge_atTop 1).mono fun _ h=>max_eq_right h
  let Y:=fun i (u:s.carrier)=>b i • X i u
  let k:=fun i (u:s.carrier)=>(b i)⁻¹*κ i u
  have proper(i:ℕ):IsProperMap (Y i):=(Homeomorph.smulOfNeZero (b i) (bp i).ne').isProperMap.comp ((Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap))
  have curvature(i:ℕ)(u:s.carrier):κ i u=surfaceCurvatureScale s.position u/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 u
  have cont(i:ℕ):Continuous (k i):=by dsimp only [k];simp only [funext (curvature i)];exact continuous_const.mul ((surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const _)
  have high:Tendsto (fun i=>k i (q i)) l atTop:=hot.congr' (eq.mono fun i same=>by simp only [k,same])
  obtain ⟨r,C,e,pos,tall,ez,moved,control⟩:=any_diverging_sequence_of_original_curvature_marks_has_cores_with_growing_own_scale_intrinsic_control_within_vanishing_true_physical_path_length_on_the_same_filter Y proper k cont q high
  have distY(i:ℕ)(u v:s.carrier):dist (Y i u) (Y i v)=b i*dist (X i u) (X i v):=by dsimp only [Y];rw [dist_smul₀,Real.norm_of_nonneg (bp i).le]
  have back(i:ℕ)(u v:s.carrier):dist (X i u) (X i v)=(b i)⁻¹*dist (Y i u) (Y i v):=by rw [distY,←mul_assoc,inv_mul_cancel₀ (bp i).ne',one_mul]
  have distance:∀ᶠ i in l,dist (Z i (r i)) (Z i (q i))≤e i:=by
    filter_upwards [moved,eq] with i data same
    have ci:=same ▸ bp i
    change dist (c i • (X i (r i)-o i)) (c i • (X i (q i)-o i))≤e i
    rw [dist_smul₀,Real.norm_of_nonneg ci.le,dist_sub_right,←same,←distY]
    exact data.2.2.dist_le
  refine ⟨r,e,ez,near.congr_dist (squeeze_zero' (.of_forall fun _=>dist_nonneg) (distance.mono fun i h=>by rwa [dist_comm]) ez),tall.congr' ?_,?_,?_⟩
  · filter_upwards [moved,eq] with i data same
    simpa only [k,same] using data.1.symm
  · filter_upwards [moved,eq] with i data same
    simpa only [div_eq_inv_mul,same] using data.2.2.of_dist_scale (inv_pos.mpr (bp i)) (back i)
  · intro K kp
    filter_upwards [control K kp,moved] with i cap data u path
    have cp:κ i (r i)=b i*C i:=by
      have a:=data.1
      dsimp only [k] at a
      rw [←div_eq_inv_mul,div_eq_iff (bp i).ne'] at a
      simpa only [mul_comm] using a
    have size:b i*(K/κ i (r i))=K/C i:=by rw [cp];field_simp [(bp i).ne',(pos i).ne']
    have bounded:=cap u (size ▸ path.of_dist_scale (bp i) (distY i))
    change (b i)⁻¹*κ i u≤2*C i at bounded
    rw [←div_eq_inv_mul,div_le_iff₀ (bp i)] at bounded
    rw [cp];nlinarith only [bounded]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_sequence_at_a_secondary_concentration_can_be_moved_by_vanishing_normalized_true_path_cost_to_curvature_cores_with_growing_self_control_in_the_same_frame
