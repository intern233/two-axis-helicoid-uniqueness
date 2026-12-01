import TwoAxisHelicoid.PaperDilationMinimalLimitAlong
import TwoAxisHelicoid.PaperRegularLimitMinimalSheet

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Center-preserving refinement: normalize actual patches in a regular spatial neighborhood while
retaining a prescribed ultrafilter on the original indices. Different
limit points may therefore share one convergence filter. -/
theorem paper_regular_normalized_patch_centered_along (s : PaperSurface)
    (l : Ultrafilter ℕ) (a : ℕ → ℝ) (positive : ∀ n,0<a n) (p : ℕ → s.carrier) {x:E3}
    (converges : Tendsto (fun n => a n•coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    {V:Set E3} (near:V∈𝓝 x) (B:ℝ)
    (bounded : ∀ᶠ n in atTop,∀ q:s.carrier,a n•coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n•s.position w) q≤B) :
    ∃ (N:ℕ) (μ:ℝ) (φ:ℕ → ℂ → s.carrier) (X:ℂ → Fin 3 → ℝ),
      let Z := fun n => centeredCurvatureDilation s.position (p (n+N)) (μ*a (n+N))
      let k := l.map (fun n => n-N)
      0<μ ∧ (∀ n,φ n 0=p (n+N)) ∧ X 0=0 ∧ AnalyticOnNhd ℝ X (ball 0 (1/4096)) ∧ HarmonicOnNhd X (ball 0 (1/4096)) ∧
      (∀ z∈ball 0 (1/4096),ConformalCoordinateDerivatives X z ∧
        Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0) ∧
      (∀ n z,z∈ball 0 (1/4096) → DifferentiableAt ℝ (Z n∘φ n) z) ∧
      TendstoLocallyUniformlyOn (fun n => Z n∘φ n) X (k:Filter ℕ) (ball 0 (1/4096)) ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (Z n∘φ n)) (fderiv ℝ X)
        (k:Filter ℕ) (ball 0 (1/4096)) := by
  classical
  obtain ⟨R,Rp,ballV⟩ := Metric.mem_nhds_iff.mp near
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
  obtain ⟨φ,G,g,X,jets,zero,_,analytic,harmonic,derivative,limit,dlimit⟩ :=
    paper_normalized_bounded_dilations_minimal_limit_along s (l.map (fun n => n-N)) b bp q normalized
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
  refine ⟨N,μ,φ,X,μp,(fun n => (jets n).1),zero,analytic,harmonic,
    fun z hz => ⟨conformal z hz,(derivative z hz).2⟩,
    fun n z hz => ((jets n).2.2.2 z hz).2.differentiableAt,limit,?_⟩
  exact (dlimit.congr (fun n z hz => ((jets n).2.2.2 z hz).2.fderiv.symm)).congr_right
    (fun z hz => (derivative z hz).1.fderiv.symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_regular_normalized_patch_centered_along
