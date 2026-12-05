import TwoAxisHelicoid.PaperAtAnyRemoteMovingMaterialMarkOneFiniteIntrinsicWindowWithAnyFixedRelativeCurvatureBoundExcludesItsLimitFromTheEntireActualSecondarySingularSet
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Even low-curvature samples cannot approach a singularity above the
variational barrier within a fixed intrinsic window of the core. A small
intrinsic neighborhood of such a sample would protect all nearby sheets. -/
theorem all_material_marks_near_any_genuine_secondary_singularity_above_the_full_upper_variational_barrier_escape_each_finite_intrinsic_window_regardless_of_their_own_curvature (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop){a:ℕ→ℝ}(p:ℕ→s.carrier){w n:E3}{A:ℝ}
    (nz:w≠0)(Ap:0<A)(un:‖n‖=1)(ap:∀i,0<a i)(az:Tendsto a (l:Filter ℕ) (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    Tendsto o (l:Filter ℕ) (𝓝 w)→Tendsto c (l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→(h i u+(A-e)/c i)*κ i u≤A)→
    ∀x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ),-A< inner ℝ x n→
    ∀M>0,∃r>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,dist (Z i u) x<r→¬HasShortPhysicalPath (X i) (p i) u (M/c i) := by
  intro X κ c o Z h pw grow law x xs level M mp
  apply uniform_physical_neighborhood_of_all_selected_points finer Z (fun i u=>¬HasShortPhysicalPath (X i) (p i) u (M/c i))
  intro v reach
  by_contra fail
  have paths:=Ultrafilter.eventually_not.mpr fail
  simp only [not_not] at paths
  let d:=(inner ℝ x n+A)/8
  have dp:0<d:=by dsimp only [d];linarith only [level]
  have threshold:-A+6*d< inner ℝ x n:=by dsimp only [d];linarith only [level]
  have height:Tendsto (fun i=>inner ℝ (Z i (v i)) n) (l:Filter ℕ) (𝓝 (inner ℝ x n)):=reach.inner tendsto_const_nhds
  have sq:Tendsto (fun i=>(c i)⁻¹ • Z i (v i)+o i) (l:Filter ℕ) (𝓝 w):=by
    simpa only [Function.comp_apply,zero_smul,zero_add] using ((tendsto_inv_atTop_zero.comp grow).smul reach).add pw
  have vw:Tendsto (fun i=>X i (v i)) (l:Filter ℕ) (𝓝 w):=sq.congr' ((grow.eventually_gt_atTop 0).mono fun i ci=>by dsimp only [Z];rw [smul_smul,inv_mul_cancel₀ ci.ne',one_smul,sub_add_cancel])
  let B:=max M d
  have bp:0<B:=mp.trans_le (le_max_left _ _)
  have bound:∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (v i) u (d/c i)→κ i u≤(A/d)*c i:=by
    filter_upwards [law (2*B) (by positivity) d dp,paths,height.eventually_const_lt threshold,grow.eventually_gt_atTop 0] with i aff first above ci u next
    have path:HasShortPhysicalPath (X i) (p i) u ((2*B)/c i):=by
      rw [mul_div_assoc]
      exact (first.mono (div_le_div_of_nonneg_right (le_max_left _ _) ci.le)).trans_double (next.mono (div_le_div_of_nonneg_right (le_max_right _ _) ci.le))
    have norm:|h i (v i)-h i u|≤d/c i:=by
      have C:=abs_real_inner_le_norm (X i (v i)-X i u) n
      rw [un,mul_one,←dist_eq_norm] at C
      dsimp only [h];rw [←inner_sub_left,sub_sub_sub_cancel_right]
      exact C.trans (by simpa only [dist_comm (X i u) (X i (v i))] using next.dist_le)
    have delta:h i (v i)-h i u≤d/c i:=(le_abs_self _).trans norm
    have times:=(le_div_iff₀ ci).mp delta
    change -A+6*d< inner ℝ (c i • (X i (v i)-o i)) n at above
    rw [real_inner_smul_left] at above
    change -A+6*d<c i*h i (v i) at above
    have coeff:d/c i≤h i u+(A-d)/c i:=by
      apply (div_le_iff₀ ci).mpr
      rw [add_mul,div_mul_cancel₀ _ ci.ne',mul_comm (h i u)]
      nlinarith only [times,above,dp]
    have var:=(mul_le_mul_of_nonneg_right coeff (surfaceCurvatureScale_nonnegative (fun z=>a i • s.position z) u)).trans (aff u path)
    change d/c i*κ i u≤A at var
    have mulBound:d*κ i u≤A*c i:=by
      have g:=mul_le_mul_of_nonneg_right var ci.le
      convert g using 1;field_simp
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    linarith only [mulBound,mul_comm d (κ i u)]
  exact (a_finite_intrinsic_window_with_any_fixed_relative_curvature_bound_at_a_moving_mark_excludes_its_limit_from_the_actual_secondary_curvature_singular_set dp (div_pos Ap dp) s l v o nz ap az grow vw reach bound) xs
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_material_marks_near_any_genuine_secondary_singularity_above_the_full_upper_variational_barrier_escape_each_finite_intrinsic_window_regardless_of_their_own_curvature
