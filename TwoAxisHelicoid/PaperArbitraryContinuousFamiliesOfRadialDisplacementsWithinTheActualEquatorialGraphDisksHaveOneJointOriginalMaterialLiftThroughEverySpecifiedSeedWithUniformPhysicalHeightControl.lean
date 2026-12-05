import TwoAxisHelicoid.PaperUniformProjectedEquatorialGraphDisksThroughAllOriginalSeedsInAFixedSphericalShellCarryArbitrarilySmallHeightsOnOneScaleIndependentRadius
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
import TwoAxisHelicoid.PaperUniformLocalMaterialInverseDisksThroughEverySufficientlyLowSeedSupplyAllCompactPlanarHeightContinuationsInsideTheOpenTrueProjectionChartRegion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Even independently obtained graph disks give a single jointly continuous
family of genuine material lifts over radial segments with moving base points. -/
theorem continuous_seed_families_of_actual_projected_material_disks_realize_all_continuously_prescribed_planar_endpoint_displacements_with_one_joint_lift_and_the_same_physical_height_budget
    {M T:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][TopologicalSpace T]
    (Y:M→E3)(yc:Continuous Y){m:E3}(unit:‖m‖=1)(base:T→M)(bc:Continuous base)
    (z:T→ℂ)(zc:Continuous z){d ε:ℝ}(dp:0<d)(ep:0<ε):
    let P:=concentrationPlaneProjection unit
    let v:=fun y:T=>P (Y (base y))
    let H:=fun p:M=>inner ℝ (Y p) m
    (∀y:T,dist (z y) (v y)<d) →
    (∀y:T,∃F:ℂ→M,ContinuousOn F (ball (v y) d) ∧ F (v y)=base y ∧
      (∀w∈ball (v y) d,dist (Y (F w)) (Y (base y))<5*d ∧ P (Y (F w))=w) ∧
      ∀w∈ball (v y) d,∀w'∈ball (v y) d,|H (F w)-H (F w')|≤ε*dist w w') →
    ∃G:C(unitInterval×T,M),(∀y,G (0,y)=base y) ∧ ∀(t:unitInterval) (y:T),
      let w:=AffineMap.lineMap (v y) (z y) (t:ℝ)
      P (Y (G (t,y)))=w ∧ G (t,y)∈OriginalProjectionChartRegion (P ∘ Y) ∧
      dist (Y (G (t,y))) (Y (base y))<5*d ∧ |H (G (t,y))-H (base y)|≤ε*d := by
  intro P v H small disks
  have vc:Continuous v:=P.continuous.comp (yc.comp bc)
  let Z:=fun w:unitInterval×T=>AffineMap.lineMap (v w.2) (z w.2) (w.1:ℝ)
  have Zc:Continuous Z:=by
    dsimp only [Z,AffineMap.lineMap_apply]
    fun_prop
  let track:C(unitInterval×T,ℂ):=⟨Z,Zc⟩
  let Q:=P ∘ Y
  obtain ⟨op,localMap⟩:=the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there Q
  let law:=fun (y:T) (_:unitInterval) (q:M)=>dist (Y q) (Y (base y))<5*d ∧ |H q-H (base y)|≤ε*d
  obtain ⟨G,g0,along⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family Q op localMap track base bc law (by
    intro y
    obtain ⟨F,fc,f0,graph,height⟩:=disks y
    let l:=fun t:unitInterval=>Z (t,y)
    have l0:l 0=v y:=AffineMap.lineMap_apply_zero _ _
    have inside(t:unitInterval):l t∈ball (v y) d := (convex_ball _ _).lineMap_mem (mem_ball_self dp) (mem_ball.mpr (small y)) t.property
    have lc:Continuous l:=Zc.comp (continuous_id.prodMk continuous_const)
    let γ:C(unitInterval,M):=⟨F ∘ l,fc.comp_continuous lc inside⟩
    refine ⟨γ,(show F (l 0)=base y by rw [l0,f0]),?_⟩
    intro t
    obtain ⟨near,pres⟩:=graph _ (inside t)
    have reg:=an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region Q isOpen_ball F fc (fun w wd=>(graph w wd).2) (inside t)
    have h:=height _ (inside t) _ (mem_ball_self dp)
    rw [f0] at h
    exact ⟨reg,pres,near,h.trans (mul_le_mul_of_nonneg_left (mem_ball.mp (inside t)).le ep.le)⟩)
  exact ⟨G,g0,fun t y=>⟨(along t y).2.1,(along t y).1,(along t y).2.2⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_seed_families_of_actual_projected_material_disks_realize_all_continuously_prescribed_planar_endpoint_displacements_with_one_joint_lift_and_the_same_physical_height_budget
