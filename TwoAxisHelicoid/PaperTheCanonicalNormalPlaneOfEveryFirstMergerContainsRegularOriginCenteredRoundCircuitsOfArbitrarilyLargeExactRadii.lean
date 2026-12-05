import TwoAxisHelicoid.PaperEveryRegularRoundCircuitSurroundingAnyNonzeroCentralSingularityHasInfinitelyManyCoherentlyOrientedWholeTurnsOnEachFixedPositiveGapLeafConvergingUniformlyToThatExactPhysicalCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_canonical_central_plane_of_any_first_merger_has_regular_origin_centered_round_circuits_at_arbitrarily_large_physical_radii
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(B:ℝ):
    let P:=concentrationPlaneProjection flat.1
    ∃R>max B 0,∃σ:C(Circle,E3),∀u,σ u∉D.P ∧ inner ℝ n (σ u)=0 ∧ P (σ u)=R • (u:ℂ) := by
  intro P
  have bad:=(flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside flat).image (fun x:E3=>‖P x‖)
  obtain ⟨R,good,large⟩:=(bad.dense_compl ℝ).exists_mem_open (isOpen_Ioi (a:=max B 0)) ⟨max B 0+1,by simp⟩
  have rp:0<R:=(le_max_right B 0).trans_lt large
  let J:=concentrationPlaneInclusion flat.1
  let σ:C(Circle,E3):=⟨fun u=>J (R • (u:ℂ)),J.continuous.comp (show Continuous (fun u:Circle=>R • (u:ℂ)) by fun_prop)⟩
  refine ⟨R,large,σ,?_⟩
  intro u
  have pr:P (σ u)=R • (u:ℂ):=(concentrationPlaneProjection_properties flat.1).1 _
  have ht:inner ℝ (σ u) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 (R • (u:ℂ))).property
  refine ⟨?_,(real_inner_comm (σ u) n).trans ht,pr⟩
  intro singular
  apply good
  refine ⟨σ u,⟨singular,ht⟩,?_⟩
  change ‖P (σ u)‖=R
  rw [pr,norm_smul,Real.norm_of_nonneg rp.le]
  simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_canonical_central_plane_of_any_first_merger_has_regular_origin_centered_round_circuits_at_arbitrarily_large_physical_radii
