import TwoAxisHelicoid.PaperTheTwoActualOriginalNormalGraphsProducedByAreaConcentrationOnEveryCompactSecondaryCoveringDiskAreSmoothWithArbitrarilySmallFirstJets
import TwoAxisHelicoid.PaperEveryActualOriginalNormalGraphInAnArbitrarilyTranslatedAndDilatedOriginalSurfaceSatisfiesTheExactWeakAreaEquationForItsOwnPhysicalHeight
import TwoAxisHelicoid.PaperExactOrderedAreaComparison
import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
import TwoAxisHelicoid.PaperCanonicalCompactTestRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- True divergent original area gives coefficient-one Jacobi stability on
each compact subdisk of a possibly multiply parametrized secondary leaf.
The weak equations are derived from the two actual ordered source sheets. -/
theorem RegularCenteredMaterialTrack.true_original_area_concentration_gives_the_full_coefficient_one_jacobi_inequality_on_every_harmonic_conformal_parameter_disk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(op:IsOpen Ω)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z)):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    coordinateToEuclidean (F 0)∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (l:Filter ℕ) →
    ∀ r>0,∀ R>r,closedBall (0:ℂ) R⊆Ω →
      ∀φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 r →
        0≤∫ z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2 := by
  intro Z conc r rp R big sub φ sφ cφ supp
  have small:closedBall (0:ℂ) r⊆Ω:=(closedBall_subset_closedBall big.le).trans sub
  have inside:ball (0:ℂ) r⊆Ω:=ball_subset_closedBall.trans small
  have ax (w:ℂ) (hw:w∈Ω):AnalyticAt ℝ F w:=
    analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom w hw).1 j)
  apply exact_ordered_physical_area_jacobi_comparison F r rp (fun w hw=>geom w (inside hw)) _ φ sφ cφ supp
  intro ε ep
  obtain ⟨δ,dp,gram⟩:=compact_normal_graph_positive_gram op (isCompact_closedBall _ _) small geom
  let η:=min δ ε
  have ep':0<η:=lt_min dp ep
  obtain ⟨i,u,v,f,g,su,sv,cf,cg,data⟩:=(track.area_concentration_at_its_center_produces_two_actual_smooth_original_normal_graphs_with_arbitrarily_small_first_jets_on_each_compact_disk finer bp normal op (fun w hw=>⟨(ax w hw).contDiffAt,(geom w hw).2.2⟩) conc r rp R big sub η ep').exists
  have ua (w:ℂ) (hw:w∈ball 0 r):|u w|+‖fderiv ℝ u w‖<η:=(data w hw).2.1
  have va (w:ℂ) (hw:w∈ball 0 r):|v w|+‖fderiv ℝ v w‖<η:=(data w hw).2.2.1
  have m1 (w:ℂ) (hw:w∈ball 0 r):Z i (f w)=
      coordinateToEuclidean (F w)+u w • euclideanUnitChartNormal F w:=(data w hw).2.2.2.1
  have m2 (w:ℂ) (hw:w∈ball 0 r):Z i (g w)=
      coordinateToEuclidean (F w)+v w • euclideanUnitChartNormal F w:=(data w hw).2.2.2.2
  have positive (h:ℂ→ℝ) (sh:ContDiffOn ℝ ∞ h (ball 0 r)) (bound:∀ w∈ball 0 r,|h w|+‖fderiv ℝ h w‖<η)
      (w:ℂ) (hw:w∈ball 0 r):0<coordinateGram (fun z=>F z+h z • harmonicChartNormal F z) w:=
    gram w (ball_subset_closedBall hw) h ((sh.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
      ((bound w hw).trans_le (min_le_left _ _))
  have localGeom:=fun z (hz:z∈ball (0:ℂ) r)=>geom z (inside hz)
  refine ⟨u,v,su,sv,every_original_normal_sheet_of_a_moving_recentered_dilation_satisfies_the_exact_weak_minimal_area_equation (s.position (q i)) (bp i) isOpen_ball localGeom su cf m1 (positive u su ua),
    every_original_normal_sheet_of_a_moving_recentered_dilation_satisfies_the_exact_weak_minimal_area_equation (s.position (q i)) (bp i) isOpen_ball localGeom sv cg m2 (positive v sv va),?_⟩
  exact fun w hw=>⟨(data w hw).1,(ua w hw).trans_le (min_le_right _ _),(va w hw).trans_le (min_le_right _ _)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.true_original_area_concentration_gives_the_full_coefficient_one_jacobi_inequality_on_every_harmonic_conformal_parameter_disk
