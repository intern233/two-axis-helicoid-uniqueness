import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- Every genuine sample near every nonzero singularity is arbitrarily
shortly joined to a divergent curvature center for which the full
surface inside the chosen spatial test window is controlled. -/
theorem every_material_sample_near_a_true_singularity_has_a_core_capturing_all_nearby_sheets
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∀T>0,∃C>0,∀ε>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
      ∃q:s.carrier,HasShortPhysicalPath (X i) p q ε ∧ K<κ i q ∧ 0<κ i q ∧
        ∀w:s.carrier,dist (X i w) (X i q)<T/κ i q →
          HasShortPhysicalPath (X i) q w (C/κ i q) ∧ κ i w≤2*κ i q:=by
  intro X κ T tp
  obtain ⟨C,J,cp,jp,all⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
  obtain ⟨B,bp,build⟩:=all s
  let R:=‖z‖/8
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  refine ⟨C,cp,?_⟩
  intro ε ep K
  let G:=max K (J/R)
  obtain ⟨h,hp,cores⟩:=every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair s ap shr z nz sing
    (min ε R) (lt_min ep rp) (C+1) (by linarith) G
  have far:∀ᶠ i in atTop,a i*B<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  refine ⟨min h R,lt_min hp rp,?_⟩
  filter_upwards [cores,far] with i gen ai
  intro p pn
  obtain ⟨q,pq,qk,qp,ctrl⟩:=gen p (ball_subset_ball (min_le_left _ _) pn)
  have point:dist (X i p) z<R:=(mem_ball.mp pn).trans_le (min_le_right _ _)
  have qdist:dist (X i q) z<2*R:=by linarith [dist_triangle (X i q) (X i p) z,pq.dist_le.trans (min_le_right ε R)]
  have size:J/κ i q<R:=by
    apply (div_lt_iff₀ qp).mpr
    have h:=(div_lt_iff₀ rp).mp ((le_max_right K (J/R)).trans_lt qk)
    linarith
  have zcap:‖z‖≤dist (X i q) z+‖X i q‖:=by simpa only [dist_zero_right,dist_comm z (X i q)] using dist_triangle z (X i q) 0
  have free:a i*B+J/κ i q≤‖X i q‖:=by dsimp [R] at *;linarith
  exact ⟨q,pq.mono (min_le_left _ _),(le_max_left _ _).trans_lt qk,qp,build (a i) (ap i) q qp free ctrl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_material_sample_near_a_true_singularity_has_a_core_capturing_all_nearby_sheets

