import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerFlatLevelEachIntermediatePositiveCurvatureMarkAndItsWholePositiveMassIntrinsicBallBelongToTheSameControlledSpatialBallComponentAsTheGivenOriginalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem definite_original_curvature_mass_in_disjoint_geometrically_shrinking_material_height_bands_of_the_same_window_forces_unbounded_compact_curvature_mass_in_that_window
    (s:PaperSurface)(l:Filter ℕ)(h:ℕ→s.carrier→ℝ)(P:ℕ→s.carrier→Prop){e:ℝ}(ep:0<e)
    (rows:∀b:ℝ,0<b→b≤1→∀ᶠ i in l,∃B:Set s.carrier,IsCompact B ∧
      (∀z∈B,P i z ∧ b/8<h i z ∧ h i z<4*b) ∧
      e≤∫ z in B,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea):
    ∀H:ℝ,∀ᶠ i in l,∃K:Set s.carrier,IsCompact K ∧ (∀z∈K,P i z) ∧
      H≤∫ z in K,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea:=by
  classical
  let g:=s.physicalInducedMetric
  let μ:=s.physicalRiemannianArea
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  let F:=fun z:s.carrier=> -2*surfaceGaussianCurvature g z
  have fc:Continuous F:=continuous_const.mul (surfaceGaussianCurvature_continuous g)
  have many(N:ℕ):∀b:ℝ,0<b→b≤1→∀ᶠ i in l,∃K:Set s.carrier,IsCompact K ∧
      (∀z∈K,P i z ∧ h i z<4*b) ∧ (N:ℝ)*e≤∫ z in K,F z ∂μ:=by
    induction N with
    | zero =>
      intro b _ _
      exact Eventually.of_forall fun i=>⟨∅,isCompact_empty,fun _ hz=>hz.elim,by simp⟩
    | succ N ih =>
      intro b bp small
      have bb:b/64≤1:=by linarith
      filter_upwards [ih (b/64) (by positivity) bb,rows b bp small] with i ⟨K,kc,kz,km⟩ ⟨B,bc,bz,bm⟩
      have dis:Disjoint K B:=Set.disjoint_left.mpr (by
        intro z kin bin
        linarith only [(kz z kin).2,(bz z bin).2.1,bp])
      have add:=setIntegral_union dis bc.measurableSet (fc.continuousOn.integrableOn_compact (μ:=μ) kc) (fc.continuousOn.integrableOn_compact (μ:=μ) bc)
      refine ⟨K∪B,kc.union bc,?_,?_⟩
      · intro z hz
        rcases hz with kin|bin
        · exact ⟨(kz z kin).1,by linarith only [(kz z kin).2,bp]⟩
        · exact ⟨(bz z bin).1,(bz z bin).2.2⟩
      · rw [add,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add km bm
  intro H
  obtain ⟨N,above⟩:=exists_nat_gt (H/e)
  filter_upwards [many N 1 zero_lt_one le_rfl] with i ⟨K,kc,kz,km⟩
  exact ⟨K,kc,fun z hz=>(kz z hz).1,((div_lt_iff₀ ep).mp above).le.trans km⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.definite_original_curvature_mass_in_disjoint_geometrically_shrinking_material_height_bands_of_the_same_window_forces_unbounded_compact_curvature_mass_in_that_window
