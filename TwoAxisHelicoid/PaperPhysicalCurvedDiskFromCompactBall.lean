import TwoAxisHelicoid.PaperPhysicalGaussDiskChords
import TwoAxisHelicoid.PaperPhysicalFiniteGaussChartSpeeds
import TwoAxisHelicoid.PaperGaussCoreUnitBounds
import TwoAxisHelicoid.PaperCompactImmersedGaussCoordinate
noncomputable section
set_option maxHeartbeats 900000
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- Nonvanishing scaled curvature on a controlled compact ball gives a uniform
curved physical chart with explicit radial speed. Neither the conformal
coordinate nor its quantitative curvature core is a hypothesis. -/
theorem physical_curved_chart_on_compact_bounded_curvature_ball {e:ℝ} (ep:0<e) :
    ∃ r m b:ℝ,0<r ∧ 0 < m ∧ 0 < b ∧ ∀
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
  [PreconnectedSpace M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
    (_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (_isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (_regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (_minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (o:SurfaceEuclideanSpace) (p:M) (a R:ℝ),0<a → 0<R → 1≤a*R →
    IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal (2*R)} →
    (∀ q,riemannianEDistOf g p q≤ENNReal.ofReal R → surfaceCurvatureScale Y q≤2*a) →
    e≤ surfaceCurvatureScale Y p/a → 1≤a*‖coordinateToEuclidean (Y p)-o‖ →
    let X:=fun q=>coordinateToEuclidean (Y q)-o
    ∃ F:ℂ→M,F 0=p ∧ (∀ z∈ball (0:ℂ) r,IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) ∧
      InjOn F (ball 0 r) ∧ ContDiffOn ℝ ∞ (X ∘ F) (ball 0 r) ∧
      ∀ z∈ball (0:ℂ) r,
        (⟪fderiv ℝ (X ∘ F) z 1,fderiv ℝ (X ∘ F) z I⟫=0 ∧ ‖fderiv ℝ (X ∘ F) z 1‖=‖fderiv ℝ (X ∘ F) z I‖) ∧
        Injective (fderiv ℝ (X ∘ F) z) ∧
        m≤ -2*surfaceGaussianCurvature g (F z)*‖fderiv ℝ (X ∘ F) z 1‖^2 ∧
        b≤ -surfaceGaussianCurvature g (F z)*‖X (F z)‖^2 ∧
        ∀ v:ℂ,‖fderiv ℝ (X ∘ F) z v‖≤38*‖X (F z)‖*‖v‖ := by
  obtain ⟨r₁,c,rp₁,rs₁,cp,core⟩:=bounded_gauss_coordinate_has_physical_curvature_core ep
  obtain ⟨r₂,rp₂,rs₂,radial⟩:=unscaled_physical_gauss_charts_have_uniform_radial_control
  let r:=min r₁ r₂
  refine ⟨r,c^2/2,c^2/4,lt_min rp₁ rp₂,by positivity,by positivity,?_⟩
  intro M _ _ _ _ _ _ _ g Y smooth isometric reg mn o p a R ap rp large compact bounded pos away X
  obtain ⟨F,G,F0,loc,an,data⟩:=immersed_gauss_coordinate_of_compact_ball_and_curvature g Y smooth isometric reg mn
    (minimal_nonpos_curv_sectional g smooth isometric reg mn) p ap rp large compact bounded
  let scale:=fun z=>a • (Y (F z)-Y p)
  let Z:=X ∘ F
  have ident:(fun z=>a⁻¹ • coordinateToEuclidean (scale z)+X p)=Z:=by
    funext z
    dsimp [scale,Z,X]
    rw [smul_smul,inv_mul_cancel₀ ap.ne',one_smul]
    abel
  have smoothData:=affine_finite_gauss_chart_geometry isOpen_ball an (X:=scale) (fun z hz=>(data z hz).2) ap (X p)
  have chords:=radial a ap scale G (X p) an data
  dsimp only at smoothData chords
  rw [ident] at smoothData chords
  have idp(u:ℂ):a⁻¹ • coordinateToEuclidean (scale u)+X p=Z u:=congrFun ident u
  simp only [idp] at chords
  have sub₁:ball (0:ℂ) r⊆ball 0 r₁:=ball_subset_ball (min_le_left _ _)
  have sub₂:ball (0:ℂ) r⊆ball 0 r₂:=ball_subset_ball (min_le_right _ _)
  have sub:ball (0:ℂ) r⊆ball 0 (1/4096):=sub₁.trans (ball_subset_ball rs₁.le)
  have cont:ContinuousOn F (ball 0 (1/4096)):=fun z hz=>(loc z hz).contMDiffAt.continuousAt.continuousWithinAt
  have curv:=core Y reg mn a ap (Y p) F G cont an data (by rw [F0];exact pos)
  have large0:1≤a*‖Z 0‖:=by change 1≤a*‖X (F 0)‖;rw [F0];exact away
  refine ⟨F,F0,fun z hz=>loc z (sub hz),?_,smoothData.1.mono sub,?_⟩
  · intro z hz w hw he
    exact chords.1 (sub₂ hz) (sub₂ hw) (congrArg X he)
  intro z hz
  obtain ⟨iso,inj,vel⟩:=smoothData.2 z (sub hz)
  let w:=‖fderiv ℝ Z z 1‖
  have aw:a*w=(1+normSq (G z))/2:=by
    dsimp only [w]
    rw [vel,norm_one,mul_one]
    field_simp
  have normG:normSq (G z)≤36:=by
    rw [normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (data z (sub hz)).1 2).trans (by norm_num)
  obtain ⟨low1,low2,high⟩:=curvature_core_bounds_from_normalized_speed cp ap (norm_nonneg _) (norm_nonneg _)
    (curv z (sub₁ hz)) (by linarith [aw,normSq_nonneg (G z)] : (1:ℝ)/2≤a*w)
    (by linarith [aw] : a*w≤19) (chords.2 large0 z (sub₂ hz))
  have curvSq:=minimal_nonpos_curv_scale_sq g smooth isometric reg mn (F z)
  refine ⟨iso,inj,?_,?_,?_⟩
  · rw [curvSq] at low1
    nlinarith only [low1]
  · rw [curvSq] at low2
    exact low2
  · intro v
    have w1:=vel 1
    rw [norm_one,mul_one] at w1
    rw [vel,←w1]
    exact mul_le_mul_of_nonneg_right high (norm_nonneg v)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_curved_chart_on_compact_bounded_curvature_ball
