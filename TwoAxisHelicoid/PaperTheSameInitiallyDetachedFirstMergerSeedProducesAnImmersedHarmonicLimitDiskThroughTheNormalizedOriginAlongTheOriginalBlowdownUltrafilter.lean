import TwoAxisHelicoid.PaperEveryInitiallyDetachedFirstMergerSeedHasActualBoundedHolomorphicGaussCoordinatesOfTheSamePositiveSizeWithAUniversalBoundOnItsOwnIntrinsicBall
import TwoAxisHelicoid.PaperCenteredLimitPatchAlong
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The selected detached first-merger marks give genuine immersed harmonic charts through the singular origin along the same original prescribed filter. The disk and its derivatives arise as limits of material parametrizations at the original scales; their centers are exactly the specified marks. -/
theorem the_same_initially_detached_first_merger_seed_has_a_centered_harmonic_immersed_limit_disk_through_the_origin_along_the_prescribed_blowdown_filter
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)
    (l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    {L:Set E3}
    (outside : ∀ y∉L,∃ U∈𝓝 y,∀ᶠ n in atTop,∀ q:s.carrier,
      a n•coordinateToEuclidean (s.position q)∉U) :
    ∃ (ψ:ℕ → ℂ → s.carrier) (P:ℂ → Fin 3 → ℝ),
      (∀ᶠ n in atTop,ψ n 0=D.point n) ∧ coordinateToEuclidean (P 0)=0 ∧
      AnalyticOnNhd ℝ P (ball 0 (1/4096)) ∧ HarmonicOnNhd P (ball 0 (1/4096)) ∧
      (∀ z∈ball 0 (1/4096),ConformalCoordinateDerivatives P z ∧
        Injective (fderiv ℝ P z) ∧ coordinateToEuclidean (P z)∈L) ∧
      (∀ n z,z∈ball 0 (1/4096) → DifferentiableAt ℝ (fun z => a n•s.position (ψ n z)) z) ∧
      TendstoLocallyUniformlyOn (fun n z => a n•s.position (ψ n z)) P (l:Filter ℕ) (ball 0 (1/4096)) ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (fun z => a n•s.position (ψ n z)))
        (fderiv ℝ P) (l:Filter ℕ) (ball 0 (1/4096)) := by
  classical
  let p:=D.point
  let x:E3:=0
  have converges:=D.collapsed
  obtain ⟨μ,μp,rows⟩:=every_initially_detached_first_merger_seed_has_its_own_uniformly_sized_centered_conformal_material_gauss_disk D
  obtain ⟨N,all⟩:=eventually_atTop.mp rows
  have each(n:ℕ):=all (n+N) (Nat.le_add_left _ _)
  choose φ G at0 loc hol data using each
  let Z:=fun n z=>(μ*a (n+N)) • (s.position (φ n z)-s.position (p (n+N)))
  obtain ⟨g,X,_,_,_,_,zero,analytic,harmonic,derivative,limit,dl⟩:=bounded_gauss_minimal_disk_limit (l.map (fun n=>n-N)) Z G (by norm_num : (0:ℝ)<1/4096) (by norm_num : (0:ℝ)<6)
    (fun n=>by dsimp only [Z,p];rw [at0,sub_self,smul_zero]) hol
    (fun n z hz=>(data n z hz).1) (fun n z hz=>(data n z hz).2)
  have conformal (z:ℂ) (hz:z∈ball 0 (1/4096)) : ConformalCoordinateDerivatives X z := by
    have nz : finiteGaussTriple (g z) 1≠0 := by
      intro eq
      have h := finiteGaussTriple_horizontal (g z) 1
      rw [eq] at h
      norm_num [nullHorizontalMinus] at h
    obtain ⟨_,aa,bb,ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) nz
    rw [conformalCoordinateDerivatives_iff_dot (derivative z hz).1.differentiableAt,
      (derivative z hz).1.fderiv]
    constructor
    · simpa only [dotProduct,pow_two] using aa.trans bb.symm
    · simpa only [dotProduct] using ab
  have jets(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):=And.intro (conformal z hz) (derivative z hz).2
  have diff(n:ℕ)(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):=((data n z hz).2).differentiableAt
  have dlimit: TendstoLocallyUniformlyOn (fun n=>fderiv ℝ (Z n)) (fderiv ℝ X) ((l.map (fun n=>n-N)):Filter ℕ) (ball 0 (1/4096)) :=
    (dl.congr (fun n z hz=>(data n z hz).2.fderiv.symm)).congr_right (fun z hz=>(derivative z hz).1.fderiv.symm)
  have center : Tendsto (fun n => a n•s.position (p n)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv x)) := by
    convert (surfaceCartesianEquiv.continuous.tendsto x).comp (converges.mono_left finer) using 1
    funext n
    simp only [p,Function.comp_apply,map_smul,surfaceCartesian_toEuclidean]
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
  · simp only [P,x,zero,smul_zero,add_zero,surfaceEuclidean_toCartesian]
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
#print axioms TwoAxisHelicoid.Paper.the_same_initially_detached_first_merger_seed_has_a_centered_harmonic_immersed_limit_disk_through_the_origin_along_the_prescribed_blowdown_filter
