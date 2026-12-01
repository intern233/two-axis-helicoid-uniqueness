import TwoAxisHelicoid.PaperCenteredNormalizedPatchAlong
import TwoAxisHelicoid.RestoreCenteredNormalizedPatchIndices

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Actual regular spatial limit patches along a prescribed common
ultrafilter. The parameter maps use the original index and original
physical scale, so any two such patches are limits of the same embedded
surfaces, without independently chosen subsequences. -/
theorem paper_regular_centered_limit_patch_along (s : PaperSurface)
    (l : Ultrafilter ℕ) (finer:(l:Filter ℕ)≤atTop)
    (a : ℕ → ℝ) (positive : ∀ n,0<a n) (p : ℕ → s.carrier) {x:E3}
    (converges : Tendsto (fun n => a n•coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    {V:Set E3} (near:V∈𝓝 x) (B:ℝ)
    (bounded : ∀ᶠ n in atTop,∀ q:s.carrier,a n•coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n•s.position w) q≤B)
    {L:Set E3}
    (outside : ∀ y∉L,∃ U∈𝓝 y,∀ᶠ n in atTop,∀ q:s.carrier,
      a n•coordinateToEuclidean (s.position q)∉U) :
    ∃ (ψ:ℕ → ℂ → s.carrier) (P:ℂ → Fin 3 → ℝ),
      (∀ᶠ n in atTop,ψ n 0=p n) ∧ coordinateToEuclidean (P 0)=x ∧
      AnalyticOnNhd ℝ P (ball 0 (1/4096)) ∧ HarmonicOnNhd P (ball 0 (1/4096)) ∧
      (∀ z∈ball 0 (1/4096),ConformalCoordinateDerivatives P z ∧
        Injective (fderiv ℝ P z) ∧ coordinateToEuclidean (P z)∈L) ∧
      (∀ n z,z∈ball 0 (1/4096) → DifferentiableAt ℝ (fun z => a n•s.position (ψ n z)) z) ∧
      TendstoLocallyUniformlyOn (fun n z => a n•s.position (ψ n z)) P (l:Filter ℕ) (ball 0 (1/4096)) ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (fun z => a n•s.position (ψ n z)))
        (fderiv ℝ P) (l:Filter ℕ) (ball 0 (1/4096)) := by
  obtain ⟨N,μ,φ,X,μp,at0,zero,analytic,harmonic,jets,diff,limit,dlimit⟩ :=
    paper_regular_normalized_patch_centered_along s l a positive p converges near B bounded
  have center : Tendsto (fun n => a n•s.position (p n)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv x)) := by
    convert (surfaceCartesianEquiv.continuous.tendsto x).comp (converges.mono_left finer) using 1
    funext n
    simp only [Function.comp_apply,map_smul,surfaceCartesian_toEuclidean]
  obtain ⟨ψ,atψ,dψ,lψ,ldψ⟩ := restore_centered_normalized_patch_indices s.position a p N μp.ne' φ 0 at0 finer center
    (fun z hz => (analytic z hz).differentiableAt) diff limit dlimit
  let P := fun z => surfaceCartesianEquiv x+μ⁻¹•X z
  have derivative (z:ℂ) (hz:z∈ball 0 (1/4096)) :
      HasFDerivAt P (μ⁻¹•fderiv ℝ X z) z :=
    (((analytic z hz).differentiableAt.hasFDerivAt).const_smul μ⁻¹).const_add _
  have ap : AnalyticOnNhd ℝ P (ball 0 (1/4096)) := by
    intro z hz
    convert! analyticAt_const.add ((analytic z hz).const_smul (c:=(μ⁻¹:ℝ))) using 1
  have hp : HarmonicOnNhd P (ball 0 (1/4096)) := by
    intro z hz
    exact (harmonicAt_const _).add ((harmonic z hz).const_smul (c:=μ⁻¹))
  refine ⟨ψ,P,atψ,?_,ap,hp,?_,dψ,lψ,ldψ⟩
  · simp only [P,zero,smul_zero,add_zero,surfaceEuclidean_toCartesian]
  · intro z hz
    refine ⟨?_,?_,?_⟩
    · rw [conformalCoordinateDerivatives_iff_dot (derivative z hz).differentiableAt,
        (derivative z hz).fderiv]
      obtain ⟨eq,orth⟩ := (conformalCoordinateDerivatives_iff_dot
        (analytic z hz).differentiableAt).mp (jets z hz).1
      simp only [_root_.smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
      exact ⟨by rw [eq],by rw [orth,mul_zero,mul_zero]⟩
    · rw [(derivative z hz).fderiv]
      intro u v equal
      exact (jets z hz).2.1 ((smul_right_injective _ (inv_ne_zero μp.ne')) equal)
    · apply limit_of_actual_points_mem_spatial_limit
        (X:=fun n q => a n•coordinateToEuclidean (s.position q)) (p:=fun n => ψ n z) _
        (show Tendsto (fun n => a n•coordinateToEuclidean (s.position (ψ n z)))
          (l:Filter ℕ) (𝓝 (coordinateToEuclidean (P z))) from ?_)
      · intro y hy
        obtain ⟨U,nu,miss⟩ := outside y hy
        exact ⟨U,nu,finer miss⟩
      · convert (coordinateToEuclidean.continuous.tendsto (P z)).comp (lψ.tendsto_at hz) using 1
        funext n
        exact (map_smul coordinateToEuclidean (a n) (s.position (ψ n z))).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_regular_centered_limit_patch_along
