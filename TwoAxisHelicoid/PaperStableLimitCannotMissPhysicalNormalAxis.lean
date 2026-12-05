import TwoAxisHelicoid.PaperActualPlaneApproximantsMeetTheirNormalAxis
import TwoAxisHelicoid.PaperPlaneParameterSeparatorObstruction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- A radial-complete stable separator cannot be approached by actual
continuous disks avoiding a fixed material normal axis. It suffices that
the axis is present at every scale; no one leaf must cross every height. -/
theorem no_complete_stable_separator_disjoint_from_true_normal_axis
    {l:Ultrafilter ℕ}{n:E3}(unit:‖n‖=1)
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
    (avoid:∀ᶠ i in (l:Filter ℕ),∀z:ℂ,∀t:ℝ,Z i z≠t • n):False:=by
  let Y := surfaceCartesianEquiv ∘ W
  have same : coordinateToEuclidean ∘ Y=W := funext (fun z => surfaceEuclidean_toCartesian _)
  have sy : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y := (surfaceCartesianEquiv.contDiff.comp sw).contMDiff
  have fill:∃h:ℝ,0<h ∧ range W={p:E3|inner ℝ p n=h}:=by
    rw [←same]
    apply And.right (a:=DifferentialGeometry.RiemannianMetricComplete g)
    apply radial_complete_halfstable_minimal_immersion_fills_plane Y sy _ _ unit _ g rad _ _ complete (k:=1) (by norm_num) _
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
  obtain ⟨h,_,full⟩:=fill
  have cross:=approximants_of_full_immersed_plane_intersect_normal_axis unit sw im full Z limit (fun K ck=>by
    obtain ⟨r,hr⟩:=ck.isBounded.subset_ball (0:ℂ)
    exact (cont (max 1 r) (zero_lt_one.trans_le (le_max_left ..))).mono (fun j hj=>hj.mono (hr.trans (ball_subset_ball (le_max_right ..)))))
  obtain ⟨i,⟨z,t,eq⟩,no⟩:=(cross.and avoid).exists
  exact no z t eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_complete_stable_separator_disjoint_from_true_normal_axis
