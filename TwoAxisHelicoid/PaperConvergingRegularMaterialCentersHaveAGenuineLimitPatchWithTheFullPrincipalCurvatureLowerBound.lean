import TwoAxisHelicoid.PaperTheFullNormalizedCurvatureLowerBoundSurvivesInTheConvergingRegularGaussJet
import TwoAxisHelicoid.PaperUniformBoundedActualGaussPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Build a genuine plaque along the specified ultrafilter with nonzero
Gauss derivative. Center convergence is required only on that filter;
the selected indices admit a uniform regular Euclidean ball. -/
theorem the_genuine_normalized_gauss_patch_of_converging_original_centers_preserves_the_physical_lower_curvature_bound (s:PaperSurface)
    (l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(a:ℕ→ℝ)(positive:∀n,0<a n)(p:ℕ→s.carrier){x:E3}
    (converges:Tendsto (fun n=>a n • coordinateToEuclidean (s.position (p n))) (l:Filter ℕ) (𝓝 x))
    {V:Set E3}(R:ℝ)(Rp:0<R)(ballV:ball x R⊆V)(B:ℝ)
    (centers:∀n,dist (a n • coordinateToEuclidean (s.position (p n))) x<R/4)
    (bound:∀n,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {e:ℝ}(low:∀n,e*a n≤ surfaceCurvatureScale s.position (p n))
    {L:Set E3}(outside:∀y∉L,∃U∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉U):
    ∃(Q:ActualRegularLimitPatch s a l L x)(g:ℂ→ℂ),AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧
      (e/(max 1 (max B (4/R))))*(1+normSq (g 0))^2≤4*‖deriv g 0‖ ∧ ∀z∈ball 0 (1/4096),HasFDerivAt Q.position
        ((max 1 (max B (4/R)))⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
  classical
  let μ := max 1 (max B (4/R))
  have μone : 1≤μ := le_max_left _ _
  have μp : 0<μ := zero_lt_one.trans_le μone
  have μB : B≤μ := (le_max_left B (4/R)).trans (le_max_right _ _)
  have μR : 4≤μ*R := (div_le_iff₀ Rp).mp ((le_max_right B (4/R)).trans (le_max_right 1 _))
  let b(n:ℕ):ℝ:=μ*a n
  have bp(n:ℕ):0<b n:=mul_pos μp (positive n)
  have normalized (n : ℕ) (w : s.carrier)
      (hw : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (p n) (b n) w)‖≤1) :
      surfaceCurvatureScale (centeredCurvatureDilation s.position (p n) (b n)) w≤2 := by
    have length : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (p n) (b n) w)‖=
        μ*dist (a n • coordinateToEuclidean (s.position w))
          (a n • coordinateToEuclidean (s.position (p n))) := by
      simp only [centeredCurvatureDilation,map_smul,map_sub,norm_smul,Real.norm_eq_abs,
        abs_of_pos (bp n),dist_eq_norm,←smul_sub,abs_of_pos (positive n)]
      change (μ*a n)*_=μ*(a n*_)
      ring
    rw [length] at hw
    have close : dist (a n • coordinateToEuclidean (s.position w))
        (a n • coordinateToEuclidean (s.position (p n)))≤R/4 := by
      apply (mul_le_mul_iff_right₀ μp).mp
      nlinarith
    have inside : a n • coordinateToEuclidean (s.position w)∈V := by
      apply ballV
      have triangle := dist_triangle (a n • coordinateToEuclidean (s.position w))
        (a n • coordinateToEuclidean (s.position (p n))) x
      exact mem_ball.mpr (by have h := (centers n); change dist (a n • coordinateToEuclidean (s.position (p n))) x<R/4 at h; linarith)
    have old := (bound n) w inside
    have scale := positive_surface_dilation_curvature s.regular_charts s.minimal (positive n) 0 w
    simp only [sub_zero] at scale
    rw [scale] at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p n) w (bp n)]
    apply (div_le_iff₀ (bp n)).mpr
    have bound := (div_le_iff₀ (positive n)).mp old
    change surfaceCurvatureScale s.position w≤2*(μ*a n)
    nlinarith [mul_le_mul_of_nonneg_right μB (positive n).le, mul_pos μp (positive n)]
  obtain ⟨φ,G,g,X,jets,zero,ag,analytic,harmonic,derivative₀,limit,dlimit⟩:=
    paper_normalized_bounded_dilations_minimal_limit_along s l b bp p normalized
  have principal:(e/μ)*(1+normSq (g 0))^2≤4*‖deriv g 0‖:=by
    apply the_full_original_curvature_lower_bound_survives_in_the_normalized_limit_gauss_jet s l b bp p φ G g
      (fun n=>(jets n).1) (fun n=>(jets n).2.2.1) (fun n=>(jets n).2.2.2) dlimit
    intro i
    apply (le_div_iff₀ (bp i)).mpr
    change e/μ*(μ*a i)≤ surfaceCurvatureScale s.position (p i)
    rw [←mul_assoc,div_mul_cancel₀ e μp.ne']
    exact low i
  have conformal (z:ℂ) (hz:z∈ball 0 (1/4096)) : ConformalCoordinateDerivatives X z := by
    have nz : finiteGaussTriple (g z) 1≠0 := by
      intro eq
      have h := finiteGaussTriple_horizontal (g z) 1
      rw [eq] at h
      norm_num [nullHorizontalMinus] at h
    obtain ⟨_,aa,bb,ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) nz
    rw [conformalCoordinateDerivatives_iff_dot (derivative₀ z hz).1.differentiableAt,
      (derivative₀ z hz).1.fderiv]
    constructor
    · simpa only [dotProduct,pow_two] using aa.trans bb.symm
    · simpa only [dotProduct] using ab
  have cdx: TendstoLocallyUniformlyOn (fun n=>fderiv ℝ (centeredCurvatureDilation s.position (p n) (b n) ∘ φ n))
      (fderiv ℝ X) (l:Filter ℕ) (ball 0 (1/4096)) :=
    (dlimit.congr (fun n z hz=>((jets n).2.2.2 z hz).2.fderiv.symm)).congr_right
      (fun z hz=>(derivative₀ z hz).1.fderiv.symm)
  have center:Tendsto (fun n=>a n • s.position (p n)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv x)):=by
    convert (surfaceCartesianEquiv.continuous.tendsto x).comp converges using 1
    funext n
    simp only [Function.comp_apply,map_smul,surfaceCartesian_toEuclidean]
  have l0:Filter.map (fun n:ℕ=>n-0) (l:Filter ℕ)=(l:Filter ℕ):=by simp
  obtain ⟨ψ,_,dψ,lψ,ldψ⟩:=restore_centered_normalized_patch_indices s.position a p 0 μp.ne' φ 0
    (fun n=>(jets n).1) finer center (fun z hz=>(analytic z hz).differentiableAt)
    (fun n z hz=>((jets n).2.2.2 z hz).2.differentiableAt)
    (by simpa only [l0,Nat.add_zero,Function.comp_def,centeredCurvatureDilation,b] using limit) (by simpa only [l0,Nat.add_zero,Function.comp_def,centeredCurvatureDilation,b] using cdx)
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
        (analytic z hz).differentiableAt).mp (conformal z hz)
      simp only [_root_.smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
      exact ⟨by rw [eq],by rw [orth,mul_zero,mul_zero]⟩
    · rw [(derivative z hz).fderiv]
      intro u v equal
      exact (derivative₀ z hz).2.1 ((smul_right_injective _ (inv_ne_zero μp.ne')) equal)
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
    fun z hz=>(data z hz).2.2,dψ,lψ,ldψ⟩,g,ag,principal,?_⟩
  intro z hz
  exact (((derivative₀ z hz).1).const_smul μ⁻¹).const_add _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_genuine_normalized_gauss_patch_of_converging_original_centers_preserves_the_physical_lower_curvature_bound
