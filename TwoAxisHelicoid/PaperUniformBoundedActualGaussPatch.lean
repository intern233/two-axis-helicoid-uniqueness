import TwoAxisHelicoid.PaperDilationMinimalLimitAlong
import TwoAxisHelicoid.FiniteGaussDifferentialMetric
import TwoAxisHelicoid.PaperRegularLimitMinimalSheet
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import TwoAxisHelicoid.RestoreCenteredNormalizedPatchIndices

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Center-preserving refinement: normalize actual patches in a regular spatial neighborhood while
retaining a prescribed ultrafilter on the original indices. Different
limit points may therefore share one convergence filter. -/
theorem paper_uniform_scale_normalized_bounded_gauss_patch_along (s : PaperSurface)
    (l : Ultrafilter ℕ) (a : ℕ → ℝ) (positive : ∀ n,0<a n) (p : ℕ → s.carrier) {x:E3}
    (converges : Tendsto (fun n => a n•coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    {V:Set E3} (R:ℝ) (Rp:0<R) (ballV:ball x R⊆V) (B:ℝ)
    (bounded : ∀ᶠ n in atTop,∀ q:s.carrier,a n•coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n•s.position w) q≤B) :
    ∃ (N:ℕ) (μ:ℝ) (φ:ℕ → ℂ → s.carrier) (X:ℂ → Fin 3 → ℝ),
      let Z := fun n => centeredCurvatureDilation s.position (p (n+N)) (μ*a (n+N))
      let k := l.map (fun n => n-N)
      μ=max 1 (max B (4/R)) ∧ 0<μ ∧ (∀ n,φ n 0=p (n+N)) ∧ X 0=0 ∧ AnalyticOnNhd ℝ X (ball 0 (1/4096)) ∧ HarmonicOnNhd X (ball 0 (1/4096)) ∧
      (∀ z∈ball 0 (1/4096),ConformalCoordinateDerivatives X z ∧
        Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0) ∧
      (∀ n z,z∈ball 0 (1/4096) → DifferentiableAt ℝ (Z n∘φ n) z) ∧
      TendstoLocallyUniformlyOn (fun n => Z n∘φ n) X (k:Filter ℕ) (ball 0 (1/4096)) ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (Z n∘φ n)) (fderiv ℝ X)
        (k:Filter ℕ) (ball 0 (1/4096)) ∧
      ∃ g:ℂ→ℂ, AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧ (∀ z∈ball 0 (1/4096), ‖g z‖≤6) ∧ ∀ z∈ball 0 (1/4096),
        HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z := by
  classical
  let μ := max 1 (max B (4/R))
  have μone : 1≤μ := le_max_left _ _
  have μp : 0<μ := zero_lt_one.trans_le μone
  have μB : B≤μ := (le_max_left B (4/R)).trans (le_max_right _ _)
  have μR : 4≤μ*R := (div_le_iff₀ Rp).mp ((le_max_right B (4/R)).trans (le_max_right 1 _))
  have centers : ∀ᶠ n in atTop,
      dist (a n • coordinateToEuclidean (s.position (p n))) x<R/4 :=
    Metric.tendsto_nhds.mp converges (R/4) (by positivity)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (bounded.and centers)
  let τ := fun n : ℕ => n+N
  have increasing : StrictMono τ := by intro m n h; dsimp [τ]; omega
  let b := fun n => μ*a (τ n)
  let q := fun n => p (τ n)
  have bp (n : ℕ) : 0<b n := mul_pos μp (positive (τ n))
  have data (n : ℕ) := tail (τ n) (Nat.le_add_left N n)
  have normalized (n : ℕ) (w : s.carrier)
      (hw : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (q n) (b n) w)‖≤1) :
      surfaceCurvatureScale (centeredCurvatureDilation s.position (q n) (b n)) w≤2 := by
    have length : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (q n) (b n) w)‖=
        μ*dist (a (τ n) • coordinateToEuclidean (s.position w))
          (a (τ n) • coordinateToEuclidean (s.position (q n))) := by
      simp only [centeredCurvatureDilation,map_smul,map_sub,norm_smul,Real.norm_eq_abs,
        abs_of_pos (bp n),dist_eq_norm,←smul_sub,abs_of_pos (positive (τ n))]
      change (μ*a (τ n))*_=μ*(a (τ n)*_)
      ring
    rw [length] at hw
    have close : dist (a (τ n) • coordinateToEuclidean (s.position w))
        (a (τ n) • coordinateToEuclidean (s.position (q n)))≤R/4 := by
      apply (mul_le_mul_iff_right₀ μp).mp
      nlinarith
    have inside : a (τ n) • coordinateToEuclidean (s.position w)∈V := by
      apply ballV
      have triangle := dist_triangle (a (τ n) • coordinateToEuclidean (s.position w))
        (a (τ n) • coordinateToEuclidean (s.position (q n))) x
      exact mem_ball.mpr (by have h := (data n).2; change dist (a (τ n) • coordinateToEuclidean (s.position (q n))) x<R/4 at h; linarith)
    have old := (data n).1 w inside
    have scale := positive_surface_dilation_curvature s.regular_charts s.minimal (positive (τ n)) 0 w
    simp only [sub_zero] at scale
    rw [scale] at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q n) w (bp n)]
    apply (div_le_iff₀ (bp n)).mpr
    have bound := (div_le_iff₀ (positive (τ n))).mp old
    change surfaceCurvatureScale s.position w≤2*(μ*a (τ n))
    nlinarith [mul_le_mul_of_nonneg_right μB (positive (τ n)).le, mul_pos μp (positive (τ n))]
  obtain ⟨φ,G,g,X,jets,zero,ag,analytic,harmonic,derivative,limit,dlimit⟩ :=
    paper_normalized_bounded_dilations_minimal_limit_along s (l.map (fun n => n-N)) b bp q normalized
  have gb (z:ℂ) (hz:z∈ball 0 (1/4096)) : ‖g z‖≤6 := by
    let T (h:ℂ):=nullRealDerivative (finiteGaussTriple h 1)
    have ev : Continuous (fun t:ℂ →L[ℝ] (Fin 3→ℝ) => ‖coordinateToEuclidean (t 1)‖):=
      (coordinateToEuclidean.continuous.comp (continuous_id.clm_apply continuous_const)).norm
    have lim:=ev.continuousAt.tendsto.comp (dlimit.tendsto_at hz)
    have h:‖coordinateToEuclidean (T (g z) 1)‖≤37/2:=by
      apply le_of_tendsto lim
      apply Filter.Eventually.of_forall
      intro j
      change ‖coordinateToEuclidean (T (G j z) 1)‖≤37/2
      rw [show T (G j z)=nullRealDerivative (finiteGaussTriple (G j z) 1) from rfl,finite_gauss_differential_speed,norm_one,mul_one,normSq_eq_norm_sq]
      have six:=((jets j).2.2.2 z hz).1
      nlinarith [norm_nonneg (G j z),mul_nonneg (sub_nonneg.mpr six) (by have :=norm_nonneg (G j z);linarith : 0≤6+‖G j z‖)]
    rw [show T (g z)=nullRealDerivative (finiteGaussTriple (g z) 1) from rfl,finite_gauss_differential_speed,norm_one,mul_one,normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (g z)]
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
  refine ⟨N,μ,φ,X,rfl,μp,(fun n => (jets n).1),zero,analytic,harmonic,
    fun z hz => ⟨conformal z hz,(derivative z hz).2⟩,
    fun n z hz => ((jets n).2.2.2 z hz).2.differentiableAt,limit,?_,g,ag,gb,fun z hz=>(derivative z hz).1⟩
  exact (dlimit.congr (fun n z hz => ((jets n).2.2.2 z hz).2.fderiv.symm)).congr_right
    (fun z hz => (derivative z hz).1.fderiv.symm)

theorem paper_uniform_scale_actual_bounded_gauss_patch (s : PaperSurface)
    (l : Ultrafilter ℕ) (finer:(l:Filter ℕ)≤atTop)
    (a : ℕ → ℝ) (positive : ∀ n,0<a n) (p : ℕ → s.carrier) {x:E3}
    (converges : Tendsto (fun n => a n•coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    {V:Set E3} (R:ℝ) (Rp:0<R) (ballV:ball x R⊆V) (B:ℝ)
    (bounded : ∀ᶠ n in atTop,∀ q:s.carrier,a n•coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n•s.position w) q≤B)
    {L:Set E3}
    (outside : ∀ y∉L,∃ U∈𝓝 y,∀ᶠ n in atTop,∀ q:s.carrier,
      a n•coordinateToEuclidean (s.position q)∉U) :
    ∃ (Q:ActualRegularLimitPatch s a l L x) (g:ℂ→ℂ),
      AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧ (∀ z∈ball 0 (1/4096),‖g z‖≤6) ∧ ∀ z∈ball 0 (1/4096),
        HasFDerivAt Q.position ((max 1 (max B (4/R)))⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1)) z := by
  obtain ⟨N,μ,φ,X,μeq,μp,at0,zero,analytic,harmonic,jets,diff,limit,dlimit,g,ag,gb,dg⟩ :=
    paper_uniform_scale_normalized_bounded_gauss_patch_along s l a positive p converges R Rp ballV B bounded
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
  have data : ∀ z∈ball 0 (1/4096),ConformalCoordinateDerivatives P z ∧
        Injective (fderiv ℝ P z) ∧ coordinateToEuclidean (P z)∈L := by
    intro z hz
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
  have atP : coordinateToEuclidean (P 0)=x := by
    simp only [P,zero,smul_zero,add_zero,surfaceEuclidean_toCartesian]
  refine ⟨⟨ψ,P,atP,ap,hp,fun z hz=>(data z hz).1,fun z hz=>(data z hz).2.1,
    fun z hz=>(data z hz).2.2,dψ,lψ,ldψ⟩,g,ag,gb,?_⟩
  intro z hz
  rw [←μeq]
  exact ((dg z hz).const_smul μ⁻¹).const_add _

end TwoAxisHelicoid.Paper
