import TwoAxisHelicoid.PaperFilledLeafMinimalParameter
import TwoAxisHelicoid.PaperPhysicalDoubleCompactBallCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Original physical multiplicity makes every smooth full plane
parameter of the filled leaf stable in its own pullback metric. -/
theorem BlowdownRegularAtlas.filled_double_stable_in_real_plane_parameter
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position) :
    letI:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold hfiner regular reg
    let g:=A.removableLeafInducedMetric hfiner regular reg
    ∀ (F:ℂ→RemovableLeafPoint (A.leaf x) S) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F),
      let h:=localPullMetric g F loc
      ∀ φ:ℂ→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      0 ≤ intrinsicJacobiEnergy h (fun z=> -2*surfaceGaussianCurvature h z) φ := by
  let _:=(A.removableLeafChartCore hfiner regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore hfiner regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold hfiner regular reg
  let g:=A.removableLeafInducedMetric hfiner regular reg
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  let Y:=@RemovableLeafPoint.cartesian (A.leaf x) S
  dsimp only
  intro F loc φ sφ cφ
  let h:=localPullMetric g F loc
  let Z:=Y ∘ F
  have physical:coordinateToEuclidean ∘ Z=X ∘ F:=funext (fun _=>surfaceEuclidean_toCartesian _)
  have gform (z:ℂ) (v w:TangentSpace 𝓘(ℝ,ℂ) z):h.inner z v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Z) z v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Z) z w):=by
    have ch:=mfderiv_comp z ((A.removableLeaf_position_immersion hfiner regular reg).1.mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))
    rw [physical,ch,localPullMetric_inner]
    rfl
  obtain ⟨c,src,tar,real,geom⟩:=A.filled_real_plane_harmonic_parameter hfiner regular reg F loc
  apply full_harmonic_parameter_intrinsic_stability h Z gform c src real geom _ φ sφ cφ
  intro test sm cp sub
  obtain ⟨r,R,rp,big,inner,outer⟩:=canonical_compact_test_has_nested_radii tar cp sub
  let G:=F ∘ c.symm
  have radius:ball (0:ℂ) r⊆c.target:=ball_subset_closedBall.trans ((closedBall_subset_closedBall big.le).trans outer)
  have cg:ContinuousOn G (ball (0:ℂ) r):=loc.contMDiff.continuous.comp_continuousOn (c.symm.continuousOn.mono radius)
  apply le_of_not_gt
  intro bad
  exact (A.negative_filled_parameter_forces_single_sheet hN_cont hN_unit hN_perp hfiner regular hits outside reg rp
    G cg (fun z hz=>geom z (radius hz)) test sm cp inner bad p.position p.mem_leaf) double

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_double_stable_in_real_plane_parameter
