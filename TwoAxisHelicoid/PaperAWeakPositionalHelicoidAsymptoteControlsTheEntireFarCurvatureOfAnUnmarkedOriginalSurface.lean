import TwoAxisHelicoid.PaperOneSidedCurvatureAtActualTransverseDiskCuts
import TwoAxisHelicoid.PaperDilatedDiskCutWindow
import TwoAxisHelicoid.PaperTubeEuclideanCoordinates
import TwoAxisHelicoid.HelicoidTangentBallSlabs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- An arbitrary properly embedded minimal punctured torus approaching the
unit helicoid has uniformly bounded curvature off a compact set. All
one-sided test disks are taken on the original surface. -/
theorem a_positional_unit_helicoid_asymptote_bounds_all_original_end_curvatures_without_any_contained_line
    (s : PaperSurface) (near : DistTendsToZero s.image (helicoidSurface 1)) :
    ∃ B C : ℝ, 0 < C ∧ ∀ p : s.carrier, B ≤ ‖coordinateToEuclidean (s.position p)‖ →
      surfaceCurvatureScale s.position p ≤ C := by
  let X := coordinateToEuclidean ∘ s.position
  have approach : ApproachesSetAtInfinity (range X) euclideanHelicoidSet := by
    rw [euclideanHelicoidSet_eq_paper]
    intro ε ep
    obtain ⟨B,hit⟩ := near ε ep
    refine ⟨B,fun x hx far => ?_⟩
    exact (Metric.infDist_lt_iff (Set.range_nonempty (helicoidMap 1))).mp (hit x hx far)
  let cm := paper_unconditional_one_sided_disk_estimate
  obtain ⟨r,B,rp,balls⟩ := approaching_helicoid_has_one_sided_balls approach cm.choose_spec.1
  obtain ⟨T,_,cut⟩ := paper_dilated_transverse_disk_cuts_in_every_window s
  refine ⟨max B (T+4*r),r⁻¹,inv_pos.mpr rp,?_⟩
  intro p far
  obtain ⟨c,n,unit,nearby,above⟩ := balls (X p) (mem_range_self p) ((le_max_left _ _).trans far)
  have nb : dist (X p) c < r := nearby.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right cm.choose 1) rp.le)
  have nc : dist (X p) c < cm.choose*r := nearby.trans_le (mul_le_mul_of_nonneg_right (min_le_left cm.choose 1) rp.le)
  have farC : 1*T + 3*r ≤ ‖c‖ := by
    have f : T+4*r ≤ ‖X p‖ := (le_max_right _ _).trans far
    have tri := norm_sub_norm_le (X p) c
    rw [←dist_eq_norm] at tri
    linarith
  obtain ⟨ρ,bounds,rim⟩ := cut 1 zero_lt_one c (2*r) (3*r) (by positivity) (by linarith) farC
  rw [show (fun q : s.carrier => (1:ℝ) • X q) = X from funext (fun q => one_smul _ _)] at rim
  have disk : regularDiskCutAt s.position c ρ := by simpa only [regularDiskCutAt,one_smul] using rim
  have rad : r ≤ ρ/2 := by linarith [bounds.1]
  have rp' : 0 < ρ := by linarith [bounds.1]
  have capped := curvature_bound_of_single_transverse_disk_on_one_side cm s.closedEmbedding s.regular_charts s.minimal p c n unit rp' disk
    (nb.trans_le rad) (nc.trans_le (mul_le_mul_of_nonneg_left rad cm.choose_spec.1.le)) (by
      intro q hq
      have cq : X q ∈ closedBall c ρ := closure_minimal
        ((connectedComponentIn_subset (X ⁻¹' ball c ρ) p).trans (preimage_mono ball_subset_closedBall))
        (isClosed_closedBall.preimage (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)) hq
      exact above _ ⟨mem_range_self q,closedBall_subset_closedBall (by linarith [bounds.2]) cq⟩)
  exact capped.trans ((inv_le_inv₀ (half_pos rp') rp).mpr rad)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positional_unit_helicoid_asymptote_bounds_all_original_end_curvatures_without_any_contained_line
