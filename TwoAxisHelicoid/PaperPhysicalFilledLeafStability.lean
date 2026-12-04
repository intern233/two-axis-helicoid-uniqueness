import TwoAxisHelicoid.PaperSpatialParameterGerm
import TwoAxisHelicoid.PaperParameterPuncturePullback
import TwoAxisHelicoid.PaperFilledParameterTestReduction

noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A spatial harmonic conformal parameter needs only take values in the
actual regular leaf. Its intrinsic smooth lift is produced internally,
as is the comparison of the original Jacobi potentials. -/
theorem BlowdownRegularAtlas.negative_spatial_parameter_forces_single_sheet

    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S)
    (Y:ℂ→Fin 3→ℝ) {Ω:Set ℂ} (op:IsOpen Ω) (pc:IsPathConnected Ω)
    (geom:∀ z∈Ω,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    (into:∀ z∈Ω,coordinateToEuclidean (Y z)∈A.leaf x)
    (φ:ℂ→ℝ) (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆Ω)
    (bad:(∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0) :
    ∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  obtain ⟨F,hF⟩:=A.harmonic_disk_smooth_intrinsic_lift hfiner regular reg Y op geom into
  let Z:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  have eq (z:ℂ) (hz:z∈Ω):Z=ᶠ[𝓝 z]Y:=Filter.eventually_of_mem (op.mem_nhds hz) fun w hw=>(hF w hw).2
  apply A.negative_parameter_test_forces_single_sheet_leaf hN_cont hN_unit hN_perp hfiner regular hits outside reg
    F Ω op (fun z hz=>(hF z hz).1) (fun z hz=>parameter_harmonic_geometry_of_germ (eq z hz) (geom z hz)) pc
  refine ⟨φ,sf,cf,sub,?_⟩
  have integral:(∫ z,planeGradientSq φ z-jacobiPotentialDensity Z z*(φ z)^2)=
      ∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2:=by
    apply integral_congr_ae (Eventually.of_forall fun z=>?_)
    by_cases hz:z∈tsupport φ
    · rw [parameter_jacobi_potential_germ (eq z (sub hz))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  exact integral.trans_lt bad

/-- A negative Jacobi test on an actual disk parameter of the filled leaf
forces multiplicity one everywhere on the original leaf. The marked
parameter set may be infinite and its local finiteness follows from the
original spatial immersion and the intrinsic geometry of the filled leaf. -/
theorem BlowdownRegularAtlas.negative_filled_parameter_forces_single_sheet

    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S)
    {c:ℂ} {R:ℝ} (rp:0<R) :
    letI := (A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
    ∀ F:ℂ→RemovableLeafPoint (A.leaf x) S,ContinuousOn F (ball c R) →
      let Y:=RemovableLeafPoint.cartesian ∘ F
      (∀ z∈ball c R,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧
         ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball c R →
        (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0 →
        ∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y := by
  let _:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
  intro F cont Y geom φ sf cf supp bad
  let T: Set (RemovableLeafPoint (A.leaf x) S):={p|p.position∈S}
  have spec:=A.removableLeaf_punctures_closed_discrete hfiner regular reg
  have fin:=immersion_finite_parameter_punctures F RemovableLeafPoint.cartesian spec.1 spec.2.1 cont
    (fun z hz=>⟨(analyticAt_pi_iff.mpr (fun k=>_root_.HarmonicAt.analyticAt ((geom z hz).1 k))).contDiffAt,(geom z hz).2.2⟩)
  obtain ⟨U,op,pc,inside,ψ,sm,cm,sub,neg⟩:=filled_disk_negative_test_avoids_punctures rp (F ⁻¹' T) (jacobiPotentialDensity Y)
    (physical_jacobi_potential_continuous isOpen_ball Y geom) fin φ sf cf supp bad
  apply A.negative_spatial_parameter_forces_single_sheet hN_cont hN_unit hN_perp hfiner regular hits outside reg
    Y op pc (fun z hz=>geom z (inside hz).1) _ ψ sm cm sub neg
  intro z hz
  exact (F z).lies.resolve_right (fun h=>(inside hz).2 h.1)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.negative_spatial_parameter_forces_single_sheet
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.negative_filled_parameter_forces_single_sheet
