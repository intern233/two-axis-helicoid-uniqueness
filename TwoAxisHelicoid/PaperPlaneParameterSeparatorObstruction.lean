import TwoAxisHelicoid.PaperStableSeparatorLimitObstruction
import TwoAxisHelicoid.PaperPhysicalLimitHeightSpeed

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Specialization of the separator obstruction to true normal-coordinate
limits. The chart traces and their disjointness are constructed directly
from the convergent physical maps. -/
theorem BlowdownRegularAtlas.no_complete_plane_parameter_separator
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (reg : x∈L \ S) {n : E3} (unit : ‖n‖=1)
    (heights : ∀ t:ℝ, 0<t → ∃ y∈A.leaf x, inner ℝ y n=t)
    {W : ℂ→E3} (sw : ContDiff ℝ ∞ W) (im : ∀ z,Injective (fderiv ℝ W z))
    (minimal : ∀ z, coordinateMeanCurvature (surfaceCartesianEquiv ∘ W) z=0)
    (pos : ∀ z, 0 < inner ℝ (W z) n)
    (g rad : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (first : ∀ z v w,g.inner z v w=inner ℝ (fderiv ℝ W z v) (fderiv ℝ W z w))
    (form : ∀ z v w,rad.inner z v w=(‖W z‖^2)⁻¹*g.inner z v w)
    (complete : DifferentialGeometry.RiemannianMetricComplete rad)
    (stable : ∀ u : ℂ→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun z => -2*surfaceGaussianCurvature g z) u)
    {Z : ℕ→ℂ→E3} (limit : TendstoLocallyUniformly Z W (l:Filter ℕ))
    (cont : ∀ R:ℝ, 0<R → ∀ᶠ j in (l:Filter ℕ), ContinuousOn (Z j) (ball (0:ℂ) R))
    (avoid : ∀ᶠ j in (l:Filter ℕ), ∀ z : ℂ, Z j z∉range (fun q : s.carrier => a j • coordinateToEuclidean (s.position q))) :
    False := by
  let Y := surfaceCartesianEquiv ∘ W
  have same : coordinateToEuclidean ∘ Y=W := funext (fun z => surfaceEuclidean_toCartesian _)
  have sy : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y := (surfaceCartesianEquiv.contDiff.comp sw).contMDiff
  apply A.no_radial_complete_halfstable_separator_limit reg unit heights Y sy _ _ _ g rad _ _ complete (k:=1) (by norm_num) _ _
  · intro z
    rw [mfderiv_eq_fderiv,show fderiv ℝ Y z=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ W z) from
      (surfaceCartesianEquiv.hasFDerivAt.comp z ((sw.contDiffAt.differentiableAt (by simp)).hasFDerivAt)).fderiv]
    exact surfaceCartesianEquiv.injective.comp (im z)
  · intro z
    simpa [chartAt_self_eq,Y] using minimal z
  · intro z
    exact (congrArg (fun f : ℂ→E3 => 0 < inner ℝ (f z) n) same).mpr (pos z)
  · intro z v w
    rw [same,mfderiv_eq_fderiv]
    exact first z v w
  · intro z v w
    change rad.inner z v w=(‖(coordinateToEuclidean ∘ Y) z‖^2)⁻¹*g.inner z v w
    rw [same]
    exact form z v w
  · intro u su supp
    simpa only [one_mul] using stable u su supp
  · intro z
    refine ⟨univ,Z,isOpen_univ,mem_univ _,by simp [chartAt_self_eq],?_,?_,?_⟩
    · intro K hk _
      obtain ⟨r,hr⟩ := hk.isBounded.subset_ball (0:ℂ)
      exact (cont (max 1 r) (zero_lt_one.trans_le (le_max_left ..))).mono (fun j hj => hj.mono (hr.trans (ball_subset_ball (le_max_right ..))))
    · have he : coordinateToEuclidean ∘ Y ∘ (chartAt ℂ z).symm = W := by
        funext y
        simpa [chartAt_self_eq,comp_apply] using congrFun same y
      rw [he]
      exact limit.tendstoLocallyUniformlyOn
    · exact avoid.mono (fun j hj w _ q h => hj w ⟨q,h.symm⟩)

#print axioms BlowdownRegularAtlas.no_complete_plane_parameter_separator
end TwoAxisHelicoid.Paper

