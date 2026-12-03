import TwoAxisHelicoid.PaperExactOrderedAreaComparison
import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperFullHarmonicParameterStability
import TwoAxisHelicoid.PaperCanonicalCompactTestRadii
import TwoAxisHelicoid.PaperDoubleNormalConstantOnLeaf

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A real double point of a physical leaf supplies stability of every entire real-plane parametrization, tested intrinsically in its own pullback metric. The sole remaining analytic input is the local ordered normal-area comparison. -/
theorem BlowdownRegularAtlas.double_leaf_stability_on_actual_planar_parameters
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (comparison:ExactOrderedAreaJacobiComparison) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    let g:=A.intrinsicLeafInducedMetric reg
    ∀ (F:ℂ→IntrinsicBlowdownLeaf A x) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F),
      let h:=localPullMetric g F loc
      ∀ φ:ℂ→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      0 ≤ intrinsicJacobiEnergy h (fun z=> -2*surfaceGaussianCurvature h z) φ := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let g:=A.intrinsicLeafInducedMetric reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  dsimp only
  intro F loc φ sφ cφ
  let h:=localPullMetric g F loc
  let Z:=Y ∘ F
  have physical:coordinateToEuclidean ∘ Z=X ∘ F:=funext (fun _=>surfaceEuclidean_toCartesian _)
  have gform (z:ℂ) (v w:TangentSpace 𝓘(ℝ,ℂ) z):h.inner z v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Z) z v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Z) z w):=by
    have ch:=mfderiv_comp z ((A.intrinsicLeaf_position_immersion reg).1.mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))
    rw [physical,ch,localPullMetric_inner]
    rfl
  obtain ⟨c,src,tar,real,geom⟩:=A.real_plane_cover_harmonic_parameter reg F loc
  apply full_harmonic_parameter_intrinsic_stability h Z gform c src real geom _ φ sφ cφ
  intro test sm cp sub
  obtain ⟨r,R,rp,big,inner,outer⟩:=canonical_compact_test_has_nested_radii tar cp sub
  let G:=F ∘ c.symm
  have sf (z:ℂ) (hz:z∈c.target) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ G z:=
    (loc.contMDiff (c.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas real hz)
  have root:HasDoubleNormalSheets s N a l S L x:=(A.double_sheet_equiv_throughout_actual_leaf
    hN_cont hN_unit hN_perp hfiner regular hits outside p.mem_leaf).mpr double
  have doubleG:HasDoubleNormalSheets s N a l S L (G 0).position:=(A.double_sheet_equiv_throughout_actual_leaf
    hN_cont hN_unit hN_perp hfiner regular hits outside (G 0).mem_leaf).mp root
  have radius:ball (0:ℂ) r⊆c.target:=ball_subset_closedBall.trans ((closedBall_subset_closedBall big.le).trans outer)
  refine comparison (Z ∘ c.symm) r rp (fun z hz=>geom z (radius hz)) ?_ test sm cp inner
  intro ε ep
  obtain ⟨_,u,v,su,sv,wu,wv,small,_⟩:=(A.double_sheet_gives_two_weak_minimal_graphs hN_cont hN_unit hN_perp
    hfiner regular hits outside reg G c.target c.open_target sf geom doubleG r rp R big outer ε ep).exists
  exact ⟨u,v,su,sv,wu,wv,small⟩

/-- Every real smooth plane parametrization of a material double leaf is intrinsically Jacobi stable in its own first fundamental form. No conformality condition on the displayed parametrization and no independent area-comparison assumption are needed. -/
theorem BlowdownRegularAtlas.physical_double_stable_in_any_smooth_plane_parameter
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    let g:=A.intrinsicLeafInducedMetric reg
    ∀ (F:ℂ→IntrinsicBlowdownLeaf A x) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F),
      let h:=localPullMetric g F loc
      ∀ φ:ℂ→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      0 ≤ intrinsicJacobiEnergy h (fun z=> -2*surfaceGaussianCurvature h z) φ := by
  exact A.double_leaf_stability_on_actual_planar_parameters hN_cont hN_unit hN_perp hfiner regular hits outside
    reg p double exact_ordered_physical_area_jacobi_comparison

end TwoAxisHelicoid.Paper
