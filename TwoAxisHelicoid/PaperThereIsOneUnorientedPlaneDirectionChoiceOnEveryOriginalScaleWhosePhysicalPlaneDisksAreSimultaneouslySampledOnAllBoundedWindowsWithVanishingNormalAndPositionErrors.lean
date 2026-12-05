import TwoAxisHelicoid.PaperEverySufficientlyLargeObservationScaleOfAnUnmarkedOriginalSurfacePhysicallySamplesOneEntireMovingCentralPlaneToArbitraryFinitePositionAndNormalAccuracy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

def SamplesOriginalCentralPlanesAtVanishingScales {P:Type*} (X N:P→E3) (n:ℝ→E3):Prop :=
  (∀r:ℝ,‖n r‖=1) ∧ ∀R ε:ℝ,0<ε → ∀ᶠ r in 𝓝[>] (0:ℝ), OriginalCentralPlaneMaterialTest X N r (n r) R ε

/-- One choice of a unit normal at each physical scale works for every
bounded observational window and all positive position and normal tolerances. -/
theorem the_unmarked_original_has_a_single_choice_of_unoriented_plane_direction_at_each_scale_whose_physical_disks_are_sampled_to_all_orders_of_accuracy
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃ n:ℝ→E3, SamplesOriginalCentralPlanesAtVanishingScales X (N ∘ X) n := by
  classical
  intro X
  let e(j:ℕ):ℝ := 1/((j:ℝ)+1)
  have ep(j:ℕ):0<e j := by dsimp [e]; positivity
  let P(r:ℝ)(j:ℕ):Prop := ∃n:E3,‖n‖=1 ∧ OriginalCentralPlaneMaterialTest X (N ∘ X) r n j (e j)
  have each(j:ℕ):∀ᶠ r in 𝓝[>] (0:ℝ),P r j := by
    obtain ⟨δ,dp,all⟩ := at_every_sufficiently_large_original_physical_scale_one_unit_normal_and_its_whole_central_plane_disk_are_sampled_by_genuine_material_positions_and_normals s normal j (ep j)
    filter_upwards [Ioo_mem_nhdsGT dp] with r hr
    exact all r hr
  let k(r:ℝ) := Nat.findGreatest (P r) ⌊r⁻¹⌋₊
  have kg:Tendsto k (𝓝[>] (0:ℝ)) atTop := by
    apply Filter.tendsto_atTop.2
    intro j
    filter_upwards [(tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).eventually_ge_atTop (j:ℝ),each j] with r above good
    exact Nat.le_findGreatest (Nat.le_floor above) good
  have existsAt : ∀ᶠ r in 𝓝[>] (0:ℝ),P r (k r) := (each 0).mono (fun r start=>Nat.findGreatest_spec (Nat.zero_le _) start)
  let n(r:ℝ):E3 := if good:P r (k r) then good.choose else EuclideanSpace.single (0:Fin 3) (1:ℝ)
  have unit(r:ℝ):‖n r‖=1 := by
    by_cases h:P r (k r)
    · simpa only [n,dite_eq_left h] using h.choose_spec.1
    · simp [n,h]
  refine ⟨n,unit,?_⟩
  intro R ε hp
  have rad:Tendsto (fun r=>(k r:ℝ)) (𝓝[>] (0:ℝ)) atTop := tendsto_natCast_atTop_atTop.comp kg
  have err:Tendsto (fun r=>e (k r)) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp kg
  filter_upwards [existsAt,rad.eventually_ge_atTop R,err.eventually_lt_const hp] with r yes radius small x xb plane
  have sampled : OriginalCentralPlaneMaterialTest X (N ∘ X) r (n r) (k r) (e (k r)) := by
    simpa only [n,dite_eq_left yes] using yes.choose_spec.2
  obtain ⟨p,near,orient⟩ := sampled x (xb.trans radius) plane
  exact ⟨p,near.trans small,orient.imp (fun h=>h.trans small) (fun h=>h.trans small)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_unmarked_original_has_a_single_choice_of_unoriented_plane_direction_at_each_scale_whose_physical_disks_are_sampled_to_all_orders_of_accuracy
