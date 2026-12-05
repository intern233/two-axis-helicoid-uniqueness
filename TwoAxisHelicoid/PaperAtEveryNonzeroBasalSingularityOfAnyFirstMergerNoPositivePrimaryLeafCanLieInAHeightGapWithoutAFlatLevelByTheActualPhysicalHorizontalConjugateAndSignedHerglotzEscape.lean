import TwoAxisHelicoid.PaperOneActualRecurrentSpiralWithAHolomorphicDiskHeightCompanionHasAnOrderedFullTurnMinimalPairAcrossItsOppositeHornAndRetainsEachFiniteClusterValueAtAllBoundedRadialAndAngularDisplacements
import TwoAxisHelicoid.PaperEveryTrueSublinearFullTurnGraphOfAnEmbeddedHarmonicDiskHasAnActualGlobalHorizontalHolomorphicCoordinateWithAUniformArbitrarilySmallRelativeOneTurnBudget
import TwoAxisHelicoid.PaperTheGlobalDiskHorizontalCoordinateAndPaidActualSpiralBudgetsOnOneDeepPhysicalSignedDomainContradictEveryFiniteClusterOfItsSameOriginalMaterialReturnOrbit
set_option maxHeartbeats 2000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem at_any_nonzero_basal_singularity_of_a_first_merger_a_positive_primary_leaf_without_an_intervening_flat_height_is_impossible_by_its_actual_recurrent_physical_conjugate
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):False:=by
  let P:=concentrationPlaneProjection flat.1
  let H:=innerSL ℝ n
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  obtain ⟨Z,F,φ,emb,ran,geo,an,rep,_,exist⟩:=one_true_exterior_spiral_simultaneously_has_a_genuine_ordered_minimal_full_turn_pair_on_its_two_sided_continuation_and_an_interval_of_physical_companion_cluster_values_under_all_bounded_radial_and_phase_displacements D flat normal ws nz wh xr xp gap
  obtain ⟨L,l1,R,r0,k,ak,Y,E,_,_,_,_,_,_,ce,ef,pair,nullPair,b₀,r,rp₀,recur⟩:=exist 0 1 zero_lt_one
  have rp:0<R:=by simpa using r0
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  let h:ℂ→ℝ:=fun z=>inner ℝ (E z) n
  let p:=materialCartesianSlopeOfLogHeight h R
  let U:=primarySignedAngularDomain L k
  have paid:=a_true_ordered_sublinear_spiral_of_an_embedded_harmonic_disk_has_a_global_holomorphic_horizontal_coordinate_and_a_single_deep_region_paying_any_prescribed_small_slope_and_relative_turn_budget D flat normal xr (gap _ ⟨xp,le_rfl⟩) (zero_lt_one.trans_le l1) rp (ε:=1) zero_lt_one kn per Z E emb ran geo ce (by
    intro z hz
    obtain ⟨land,proj,height,_⟩:=ef z hz
    exact ⟨land,proj,by simpa only [act] using height⟩) (by simpa only [act] using pair) (by simpa only [act] using nullPair)
  obtain ⟨W,U₀,Q,q1,b,η,C,ηp,cp,η8,budget,aw,ori,data⟩:=paid
  obtain ⟨j,inc,_,rec⟩:=recur b₀ (mem_ball_self rp₀)
  apply the_actual_global_disk_horizontal_coordinate_and_the_paid_true_spiral_budgets_on_any_deep_physical_signed_domain_exclude_every_finite_cluster_along_its_same_original_return_orbit Z E Y P (fun q=>inner ℝ q n) φ F W U₀ b rp U Q k (zero_lt_one.trans_le q1) ak η C ηp cp η8 budget emb (fun z hz=>⟨(geo z hz).1,(geo z hz).2.2⟩) an aw (fun z hz=>⟨(rep z hz).1.trans (act _).symm,(rep z hz).2⟩) ori ce
  · intro z hz
    obtain ⟨land,proj,height,_⟩:=ef z hz
    exact ⟨ran.symm ▸ land,proj,by simpa only [Function.comp_apply,act] using height.1⟩
  · exact data
  · exact fun z hz=>(ef z hz).2.2.2
  · exact ⟨j,b₀,inc,rec⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_any_nonzero_basal_singularity_of_a_first_merger_a_positive_primary_leaf_without_an_intervening_flat_height_is_impossible_by_its_actual_recurrent_physical_conjugate
