import TwoAxisHelicoid.PaperGenuineSecondaryCurvatureConcentrationAtTheLimitOfARemoteMarkedSequenceIsAlwaysRealizedByStrongCoresWithinVanishingNormalizedTrueMaterialPathLengthOfThoseMarks
import TwoAxisHelicoid.PaperEveryActualMaterialMarkNearAGenuineSecondarySingularityAboveTheFullUpperVariationalBarrierEscapesEveryFiniteIntrinsicWindowOfTheCoreRegardlessOfItsOwnCurvature
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem a_vanishing_positive_height_curvature_bound_on_all_fixed_true_path_windows_forces_every_sheet_near_a_positive_secondary_singularity_to_escape_each_such_window (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop){a c:ℕ→ℝ}(p:ℕ→s.carrier){w n:E3}(nz:w≠0)
    (ap:∀i,0<a i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(grow:Tendsto c (l:Filter ℕ) atTop){e:ℕ→ℝ}(ez:Tendsto e (l:Filter ℕ) (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let o:=fun i=>X i (p i)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    Tendsto o (l:Filter ℕ) (𝓝 w)→
    (∀M>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→inner ℝ (Z i u) n*((c i)⁻¹*κ i u)≤e i)→
    ∀x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ),0< inner ℝ x n→
    ∀M>0,∃r>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,dist (Z i u) x<r→¬HasShortPhysicalPath (X i) (p i) u (M/c i) := by
  intro X o κ Z pw law x hit positive M mp
  apply uniform_physical_neighborhood_of_all_selected_points finer Z (fun i u=>¬HasShortPhysicalPath (X i) (p i) u (M/c i))
  intro q near
  by_contra fail
  have paths:=Ultrafilter.eventually_not.mpr fail
  simp only [not_not] at paths
  have sum:Tendsto (fun i=>(c i)⁻¹ • Z i (q i)+o i) (l:Filter ℕ) (𝓝 w):=by simpa only [Function.comp_apply,zero_smul,zero_add] using ((tendsto_inv_atTop_zero.comp grow).smul near).add pw
  have qw:Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 w):=sum.congr' ((grow.eventually_gt_atTop 0).mono fun i ci=>by dsimp only [Z];rw [smul_smul,inv_mul_cancel₀ ci.ne',one_smul,sub_add_cancel])
  obtain ⟨r,δ,dz,rx,hot,step,_⟩:=every_true_secondary_singularity_on_the_limit_of_remote_material_marks_admits_strong_curvature_cores_at_vanishing_normalized_true_path_length_from_the_marks_themselves s l finer q o nz ap az grow qw near hit
  let d:=inner ℝ x n/2
  have dp:0<d:=half_pos positive
  have gain:d< inner ℝ x n:=half_lt_self positive
  have heights:Tendsto (fun i=>inner ℝ (Z i (r i)) n) (l:Filter ℕ) (𝓝 (inner ℝ x n)):=rx.inner tendsto_const_nhds
  have no:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [law (2*M) (by positivity),paths,step,dz.eventually_lt_const mp,grow.eventually_gt_atTop 0,ez.eventually_lt_const dp,heights.eventually_const_lt gain,hot.eventually_ge_atTop 1] with i cap a b small ci low high curved
    have joined:=a.trans_double (b.mono (div_le_div_of_nonneg_right small.le ci.le))
    rw [←mul_div_assoc] at joined
    have bound:=cap _ joined
    have pos:0≤ inner ℝ (Z i (r i)) n:=dp.le.trans high.le
    have bigger:=mul_le_mul_of_nonneg_left curved pos
    rw [mul_one] at bigger
    exact low.not_ge (high.le.trans (bigger.trans bound))
  exact no.exists.elim (fun _ g=>g)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_vanishing_positive_height_curvature_bound_on_all_fixed_true_path_windows_forces_every_sheet_near_a_positive_secondary_singularity_to_escape_each_such_window
