import TwoAxisHelicoid.PaperEveryVanishingSpatialCeilingOnAnExpandingOriginalIntrinsicDiskAtAMovingSecondaryConcentrationForcesUnboundedCompactMaterialCurvatureMassOutsideThatEntireDiskButJoinedToItsCenterInEverySmallSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem a_single_shrinking_spatial_ball_about_the_same_moving_mark_contains_compact_material_mass_tending_to_infinity_whose_marks_are_all_joined_to_the_center_there_and_stay_outside_the_growing_intrinsic_disk
    (s:PaperSurface)(l:Filter ℕ)(finer:l≤atTop)(Z:ℕ→s.carrier→E3)(p:ℕ→s.carrier)(P:ℕ→s.carrier→Prop)
    (large:∀R>0,∀H:ℝ,∀ᶠ i in l,∃B:Set s.carrier,IsCompact B ∧
      (∀z∈B,JoinedIn ((Z i) ⁻¹' ball 0 R) (p i) z ∧ P i z) ∧
      H≤∫ z in B,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea):
    ∃(r:ℕ→ℝ)(B:ℕ→Set s.carrier),(∀i,0<r i) ∧ Tendsto r l (𝓝 0) ∧
      (∀ᶠ i in l,IsCompact (B i) ∧ ∀z∈B i,JoinedIn ((Z i) ⁻¹' ball 0 (r i)) (p i) z ∧ P i z) ∧
      Tendsto (fun i=>∫z in B i,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea) l atTop:=by
  classical
  let h:=fun k:ℕ=>(k:ℝ)+1
  have hp(k:ℕ):0<h k:=by dsimp only [h];positivity
  let mass:=fun B:Set s.carrier=>∫z in B,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea
  let test:=fun k i (B:Set s.carrier)=>IsCompact B ∧ (∀z∈B,JoinedIn ((Z i) ⁻¹' ball 0 ((h k)⁻¹)) (p i) z ∧ P i z) ∧ h k ≤ mass B
  have each(k:ℕ):∀ᶠ i in l,∃B,test k i B:=large _ (inv_pos.mpr (hp k)) _
  obtain ⟨j,jg,ok⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃B,test k i B) each
  let w:=fun i=>h (j i)
  have wg:Tendsto w l atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (j i:ℝ)≤w i by dsimp only [w,h];linarith))
    exact tendsto_natCast_atTop_atTop.comp jg
  let K:=fun i=>if o:∃B,test (j i) i B then o.choose else ∅
  have select:∀ᶠ i in l,test (j i) i (K i):=by
    filter_upwards [ok] with i yes
    simpa only [K,dite_eq_left yes] using yes.choose_spec
  exact ⟨fun i=>(w i)⁻¹,K,fun i=>inv_pos.mpr (hp _),tendsto_inv_atTop_zero.comp wg,select.mono (fun i a=>⟨a.1,a.2.1⟩),tendsto_atTop_mono' _ (select.mono (fun i a=>a.2.2)) wg⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_shrinking_spatial_ball_about_the_same_moving_mark_contains_compact_material_mass_tending_to_infinity_whose_marks_are_all_joined_to_the_center_there_and_stay_outside_the_growing_intrinsic_disk
