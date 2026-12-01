import TwoAxisHelicoid.PaperDilationMinimalLimit
import TwoAxisHelicoid.LocalSetLimitPointSequences

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A convergent sequence of points in the regular curvature region of
actual dilations yields a genuine analytic minimal sheet through the
spatial limit point. The whole sheet lies in the actual closed spatial
limit. Its scale and uniform conformal coordinates are constructed from
the neighborhood curvature bound. -/
theorem paper_regular_sequence_minimal_sheet (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (p : ℕ → s.carrier) {x : E3}
    (converges : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    {V : Set E3} (near : V∈𝓝 x) (B : ℝ)
    (bounded : ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V →
        surfaceCurvatureScale (fun w => a n • s.position w) q≤B)
    {L : Set E3}
    (outside : ∀ y∉L, ∃ U∈𝓝 y, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q)∉U) :
    ∃ (μ : ℝ) (X : ℂ → Fin 3 → ℝ), 0<μ ∧ X 0=0 ∧
      AnalyticOnNhd ℝ X (ball 0 (1/4096)) ∧ HarmonicOnNhd X (ball 0 (1/4096)) ∧
      ∀ z∈ball 0 (1/4096), Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0 ∧
        x+μ⁻¹ • coordinateToEuclidean (X z)∈L := by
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
  obtain ⟨φ,G,l,g,X,finer,_,zero,_,analytic,harmonic,derivative,limit,_⟩ :=
    paper_normalized_bounded_dilations_minimal_limit s b bp q normalized
  refine ⟨μ,X,μp,zero,analytic,harmonic,?_⟩
  intro z hz
  refine ⟨(derivative z hz).2.1,(derivative z hz).2.2,?_⟩
  have tailLimit : Tendsto τ (l : Filter ℕ) atTop := increasing.tendsto_atTop.mono_left finer
  have centerLimit := converges.comp tailLimit
  have normalLimit := (coordinateToEuclidean.continuous.tendsto (X z)).comp (limit.tendsto_at hz)
  have actualLimit : Tendsto (fun n => a (τ n) • coordinateToEuclidean (s.position (φ n z)))
      (l : Filter ℕ) (𝓝 (x+μ⁻¹ • coordinateToEuclidean (X z))) := by
    convert centerLimit.add (normalLimit.const_smul μ⁻¹) using 1
    funext n
    change a (τ n) • coordinateToEuclidean (s.position (φ n z))=
      a (τ n) • coordinateToEuclidean (s.position (p (τ n)))+
        μ⁻¹ • coordinateToEuclidean (b n • (s.position (φ n z)-s.position (q n)))
    rw [map_smul,map_sub,smul_smul]
    have coefficient : μ⁻¹*b n=a (τ n) := by dsimp [b]; rw [←mul_assoc,inv_mul_cancel₀ μp.ne',one_mul]
    rw [coefficient,smul_sub]
    dsimp [q]
    abel
  apply limit_of_actual_points_mem_spatial_limit (X:=fun n w => a (τ n) • coordinateToEuclidean (s.position w))
    (p:=fun n => φ n z) _ actualLimit
  intro y hy
  obtain ⟨U,nearU,miss⟩ := outside y hy
  exact ⟨U,nearU,tailLimit.eventually miss⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_regular_sequence_minimal_sheet
