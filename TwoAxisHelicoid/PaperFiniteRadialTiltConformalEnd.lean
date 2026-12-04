import TwoAxisHelicoid.PaperProperLaplacianShellEnergy
import TwoAxisHelicoid.PaperOriginalRadialExhaustion
import TwoAxisHelicoid.PaperOriginalPositiveRadialLaplacian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal TwoAxisHelicoid.PlateauOperators

/-- A single proper smooth physical exhaustion with integrable (signed) intrinsic Laplacian
gives the complex structure required in Construction-Theorem 2.9(2). -/
theorem paper_construction_2_9_part_2_of_integrable_exhaustion_laplacian
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (u:s.carrier→ℝ) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u) (pos:∀q,0≤u q) (esc:Tendsto u (cocompact s.carrier) atTop)
    (mass:Integrable (ΔG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨u,sm⟩) s.physicalRiemannianArea):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=ChartedSpace.locallyCompactSpace ℂ s.carrier
  let _:=s.closedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨C,shell⟩:=proper_integrable_laplacian_controls_shell_energy s.physicalInducedMetric u sm esc mass
  exact paper_construction_2_9_part_2_of_shell_energies s hs normal hS u sm pos esc (C:=C) shell

theorem original_geometric_normal_in_physical_chart (s:PaperSurface) {M:Set E3} (hs:s.image=M)
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N):
    let X:=coordinateToEuclidean ∘ s.position
    Continuous (N ∘ X) ∧ (∀p,‖N (X p)‖=1) ∧ ∀p v,inner ℝ
      (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N (X p))=0:=by
  intro X
  have ix(q:s.carrier):X q∈M:=hs ▸ mem_range_self q
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have cn:Continuous (N ∘ X):=continuousOn_univ.mp (normal.continuous.comp cx.continuousOn (fun q _=>ix q))
  have orth(p:s.carrier)(v:ℂ):inner ℝ
      (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N (X p))=0:=by
    let e:=chartAt ℂ p
    have hp:=mem_chart_source ℂ p
    have dx:DifferentiableAt ℝ (s.position ∘ e.symm) (e p):=(s.regular_charts p (e p) (e.map_source hp)).1.differentiableAt (by simp)
    have d:HasFDerivAt (X ∘ e.symm) (coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ e.symm) (e p))) (e p):=
      coordinateToEuclidean.hasFDerivAt.comp _ dx.hasFDerivAt
    have h:=normal.perpendicular _ _ _ d (.of_forall fun w=>ix (e.symm w)) v
    change inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ e.symm) (e p) v)) (N (X (e.symm (e p))))=0 at h
    rwa [e.left_inv hp] at h
  exact ⟨cn,fun q=>normal.unit _ (ix q),orth⟩

/-- Finite total regularized radial tilt, measured on the original surface and with its
actual normal, forces a conformal puncture for its given induced complex structure. -/
theorem paper_construction_2_9_part_2_of_finite_original_radial_tilt
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (mass:(s.physicalRiemannianArea.withDensity (fun q=>ENNReal.ofReal
      (regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position q)) (N (coordinateToEuclidean (s.position q)))))) univ<⊤):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let X:=coordinateToEuclidean ∘ s.position
  let μ:=s.physicalRiemannianArea
  let W:=fun q=>regularizedPhysicalRadialTilt (X q) (N (X q))
  have ix(q:s.carrier):X q∈M:=hs ▸ mem_range_self q
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have cn:Continuous (N ∘ X):=continuousOn_univ.mp (normal.continuous.comp cx.continuousOn (fun q _=>ix q))
  have wc:Continuous W:=by
    change Continuous (fun q=>(1+(inner ℝ (X q) ((N ∘ X) q))^2)/(1+‖X q‖^2)^2)
    exact (continuous_const.add ((cx.inner cn).pow 2)).div ((continuous_const.add (cx.norm.pow 2)).pow 2)
      (fun q=>by positivity)
  have wn(q:s.carrier):0≤W q:=by dsimp only [W,regularizedPhysicalRadialTilt];positivity
  have fin:Integrable W μ:=by
    refine ⟨wc.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    change (∫⁻q,‖W q‖ₑ ∂μ)<⊤
    have mt:(μ.withDensity (fun q=>ENNReal.ofReal (W q))) univ<⊤:=mass
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at mt
    have eq(q:s.carrier):‖W q‖ₑ=ENNReal.ofReal (W q):=Real.enorm_of_nonneg (wn q)
    simp_rw [eq];exact mt
  have orth:=(original_geometric_normal_in_physical_chart s hs normal).2.2
  have eq:(ΔG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩) =
      (fun q=>4*W q):=funext fun p=>s.original_log_radius_laplacian (N ∘ X) (fun q=>normal.unit _ (ix q)) orth p
  apply paper_construction_2_9_part_2_of_integrable_exhaustion_laplacian s hs normal hS s.physicalLogRadius s.physical_log_radius_smooth
    (fun q=>Real.log_nonneg (by change 1≤1+‖X q‖^2;linarith [sq_nonneg (‖X q‖)])) s.physical_log_radius_exhausts
  rw [eq];exact fin.const_mul 4
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_finite_original_radial_tilt
