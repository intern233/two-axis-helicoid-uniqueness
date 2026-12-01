import TwoAxisHelicoid.AlmostFlatSubsectorScaleHalfStable
import TwoAxisHelicoid.AlmostFlatSubsectorScaleSector
import TwoAxisHelicoid.AlmostFlatSubsectorChartFermi
import TwoAxisHelicoid.IntrinsicBallContainment

/-!
CM I §II.1, Package B3: **Corollary II.1.34** (= CM II Corollary 4.2) on a
smooth isometric minimal immersion with nonpositive curvature, `½`-stable on
an open set containing the `r₁/8`-tube of the sector. The surface need not be
embedded, simply connected or complete; the sector is the image of the
exponential polar strip about `y`, and the exponential map need not be
injective.

The surface-free core `AlmostFlatSectorStatement` (A0, discharged in A9 by
`almost_flat_sector_statement_exists`) is an explicit hypothesis, with
`c = 1/2`, base-length factor `Λ = 1`, turning bound `K₀ = C₀` and curvature
bound `Cs = almostFlatScaleHalfStableBound`. The remaining inputs are proved:
* B1: the polar sector chart (`almost_flat_scale_polar_chart`), with
  `k_g ≥ 1/r₁` on the base circle;
* A10: the chart transfer (`almost_flat_chart_fermi_surface`,
  `almost_flat_chart_stability`), which gives the Fermi strip, `|A|² = 2κ²`
  and the strip `½`-stability;
* B2: [Sc] for `½`-stable regions (`almost_flat_scale_local_weighted_curvature`),
  which gives `|A|² ≤ Cs/r₁²` on the strip;
* the radial distance and the extrinsic base-curve bound
  (`AlmostFlatSubsectorScaleSector`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The [Sc] constant for `½`-stable sectors: `|A|² ≤ almostFlatScaleHalfStableBound / r₁²`
on the strip when the `r₁/8`-tube is `½`-stable (`|A|² = 2κ²`, `κ ≤ 96 C / r₁`). -/
def almostFlatScaleHalfStableBound : ℝ := 2*(96*universalWeightedStableCurvatureConstant)^2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- **[Sc] read on a parameter strip (Package B2).** Let `Φ` be a local
diffeomorphism of an open `W ⊇` closed strip into a minimal immersion, with
pullback metric `dt² + J² ds²`, and let the surface be `c`-weighted stable
(`c ≥ 1/2`, e.g. `½`-stable) for tests supported in `U`. If the closed
`r₁/8`-ball about every point of the closed strip is compact and lies in `U`,
then `0 ≤ |A|² ≤ almostFlatScaleHalfStableBound / r₁²` on the closed strip.
No injectivity of `Φ` and no connectedness of the surface is used. -/
theorem almost_flat_scale_half_stable_potential
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {c : ℝ} (half : 1/2≤c) {U : Set M}
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f⊆U →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*c*surfaceGaussianCurvature g x) f)
    {Φ : ℂ → M} {W : Set ℂ} (openW : IsOpen W)
    (localΦ : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ W)
    {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J) (positiveJ : ∀ z,0<J z)
    (pullback : ∀ z∈W,pullbackMetricCoefficients g Φ z=polarDiagonalBilinear J z)
    {L R r₁ : ℝ} (positiveR₁ : 0<r₁) (closed : almostFlatClosedStrip L R⊆W)
    (compactTube : ∀ z∈almostFlatClosedStrip L R,
      IsCompact {x | riemannianEDistOf g (Φ z) x≤ENNReal.ofReal (r₁/8)})
    (tube : ∀ z∈almostFlatClosedStrip L R,
      {x | riemannianEDistOf g (Φ z) x≤ENNReal.ofReal (r₁/8)}⊆U) :
    ∀ z∈almostFlatClosedStrip L R,
      0≤almostFlatPotential J z ∧ almostFlatPotential J z≤almostFlatScaleHalfStableBound/r₁^2 := by
  obtain ⟨-,-,-,potentialScale,potentialNonneg⟩ :=
    almost_flat_chart_fermi_surface g smooth isometric regular minimal openW localΦ smoothJ
      positiveJ pullback closed
  intro z hz
  have hzW := closed hz
  refine ⟨potentialNonneg z hzW,?_⟩
  rw [potentialScale z hzW]
  have estimate := almost_flat_scale_local_weighted_curvature g smooth isometric regular minimal
    nonpositive half stable (Φ z) (by positivity) (compactTube z hz) (tube z hz)
  have κnonneg := surfaceCurvatureScale_nonnegative Y (Φ z)
  have upper : surfaceCurvatureScale Y (Φ z)≤96*universalWeightedStableCurvatureConstant/r₁ := by
    rw [le_div_iff₀ positiveR₁]
    nlinarith
  have square : surfaceCurvatureScale Y (Φ z)^2≤(96*universalWeightedStableCurvatureConstant/r₁)^2 :=
    pow_le_pow_left₀ κnonneg upper 2
  have constant : almostFlatScaleHalfStableBound/r₁^2=
      2*(96*universalWeightedStableCurvatureConstant/r₁)^2 := by
    unfold almostFlatScaleHalfStableBound
    field_simp
  rw [constant]
  linarith

variable [PreconnectedSpace M]

/-- **CM I Corollary II.1.34** (CM II Corollary 4.2), for an immersed minimal
surface that is `½`-stable on an open set `U` containing the `r₁/8`-tube of
the polar sector `S = {exp_y(r e^{iθ}) : r₁ ≤ r ≤ r₁ + Ω₁²ω₀ r₁, θ₁ ≤ θ ≤ θ₂}`
over the arc `γ = {exp_y(r₁ e^{iθ}) : θ₁ ≤ θ ≤ θ₂}` of `∂B_{r₁}(y)`, with
`Length γ = m₁ r₁` and `∫_γ k_g ≤ C₀ m₁`. Given the core statement for these
constants, `S` contains an `N`-valued graph over `Ω₁ r₁ < r < ω₀ Ω₁ r₁` with
gradient `≤ ε` and `|A| ≤ ε / r`, and `dist_S(γ, Σ_N) < 4 Ω₁ r₁`. -/
theorem almost_flat_scale_half_stable_graph {ω₀ ε C₀ : ℝ} {N m₁ : ℕ} {Ω₁ : ℝ}
    (core : AlmostFlatSectorStatement ω₀ (ε/2) N (1/2) 1 C₀ almostFlatScaleHalfStableBound m₁ Ω₁)
    (largeω₀ : 8<ω₀) (positiveε : 0<ε) (positiveN : 0<N) (positiveΩ : 0<Ω₁)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {U : Set M}
    (halfStable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f⊆U →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*(1/2)*surfaceGaussianCurvature g x) f)
    (y : M) (origin : Y y=0) {r₁ θ₁ θ₂ : ℝ} (positiveR₁ : 0<r₁) (ordered : θ₁<θ₂)
    (compact : IsCompact {x | riemannianEDistOf g y x≤ENNReal.ofReal (2*r₁+Ω₁^2*ω₀*r₁)})
    (length : ∫ θ in θ₁..θ₂,almostFlatScalePolarDensity g y (polarParameterCLM (r₁,θ))=m₁*r₁)
    (turning : ∫ θ in θ₁..θ₂,
      radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r₁,θ))≤C₀*m₁)
    (tube : ∀ r∈Icc r₁ (r₁+Ω₁^2*ω₀*r₁),∀ θ∈Icc θ₁ θ₂,
      {x | riemannianEDistOf g (almostFlatScalePolarPoint g y r θ) x≤ENNReal.ofReal (r₁/8)}⊆U) :
    ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u (Ω₁*r₁) (ω₀*Ω₁*r₁) α N ε ∧
      (∀ w∈almostFlatLogRegion (Ω₁*r₁) (ω₀*Ω₁*r₁) α N,
        ∃ r∈Icc r₁ (r₁+Ω₁^2*ω₀*r₁),∃ θ∈Icc θ₁ θ₂,Ψ w=almostFlatScalePolarPoint g y r θ) ∧
      ∃ w∈almostFlatLogRegion (Ω₁*r₁) (ω₀*Ω₁*r₁) α N,∃ θ∈Icc θ₁ θ₂,
        riemannianEDistOf g (almostFlatScalePolarPoint g y r₁ θ) (Ψ w)<ENNReal.ofReal (4*Ω₁*r₁) := by
  have positiveω₀ : 0<ω₀ := by linarith
  obtain ⟨R,hR⟩ : ∃ R : ℝ,R=Ω₁^2*ω₀*r₁ := ⟨_,rfl⟩
  have positiveR : 0<R := by rw [hR]; positivity
  obtain ⟨L,hL⟩ : ∃ L : ℝ,L=θ₂-θ₁ := ⟨_,rfl⟩
  have positiveL : 0<L := by rw [hL]; linarith
  rw [←hR] at compact tube ⊢
  -- B1: the polar sector chart
  obtain ⟨W,J,chart⟩ := almost_flat_scale_polar_chart g nonpositive y positiveR₁ positiveR.le θ₁
    compact
  let Φ := almostFlatScalePolarChart g y r₁ θ₁
  have pointΦ (z : ℂ) : Φ z=almostFlatScalePolarPoint g y (r₁+z.re) (θ₁+z.im) := rfl
  have closedW : almostFlatClosedStrip L R⊆W := fun z hz => chart.band z hz.1 hz.2.1
  have stripW : almostFlatStrip L R⊆W :=
    (almostFlatStrip_subset_closedStrip L R).trans closedW
  -- A10: the Fermi strip, `|A|² = 2κ²` and chart invariance of `κ`
  obtain ⟨fermi,-,scaleEq,-,-⟩ :=
    almost_flat_chart_fermi_surface g smooth isometric regular minimal chart.openW chart.diffeo
      chart.smoothJ chart.positiveJ chart.metric closedW
  have domain (z : ℂ) (hz : z∈ball (0:ℂ) (2*r₁+R)) : normalFrame g y z∈expDomain g y :=
    framed_exp_domain_of_compact_distance_ball g y compact hz
  -- the tube balls
  have tubeBall (z : ℂ) (hz : z∈almostFlatClosedStrip L R) :
      IsCompact {x | riemannianEDistOf g (Φ z) x≤ENNReal.ofReal (r₁/8)} ∧
        {x | riemannianEDistOf g (Φ z) x≤ENNReal.ofReal (r₁/8)}⊆U := by
    have hzW := closedW hz
    have subset := intrinsic_surface_ball_subset_of_radius_sum g y (Φ z) (d := r₁+z.re)
      (r := r₁/8) (R := 2*r₁+R) (by linarith [hz.1]) (by positivity) (chart.distance z hzW)
      (by linarith [hz.2.1])
    refine ⟨compact.of_isClosed_subset
      (intrinsic_surface_closed_ball_isClosed g (Φ z) (by positivity)) subset,?_⟩
    exact tube (r₁+z.re) ⟨by linarith [hz.1],by linarith [hz.2.1]⟩ (θ₁+z.im)
      ⟨by linarith [hz.2.2.1],by linarith [hz.2.2.2]⟩
  -- B2: `0 ≤ |A|² ≤ Cs / r₁²` on the strip
  have potentialBound (z : ℂ) (hz : z∈almostFlatStrip L R) :
      0≤almostFlatPotential J z ∧ almostFlatPotential J z≤almostFlatScaleHalfStableBound/r₁^2 :=
    almost_flat_scale_half_stable_potential g smooth isometric regular minimal nonpositive
      (c := 1/2) le_rfl halfStable chart.openW chart.diffeo chart.smoothJ chart.positiveJ
      chart.metric positiveR₁ closedW (fun z hz => (tubeBall z hz).1) (fun z hz => (tubeBall z hz).2)
      z (almostFlatStrip_subset_closedStrip L R hz)
  -- A10: `½`-stability of the strip
  have into : Φ '' almostFlatStrip L R⊆U := by
    rintro _ ⟨z,hz,rfl⟩
    apply (tubeBall z (almostFlatStrip_subset_closedStrip L R hz)).2
    show riemannianEDistOf g (Φ z) (Φ z)≤_
    rw [riemannianEDistOf_self]
    exact zero_le
  have stability := almost_flat_chart_stability g halfStable chart.openW chart.diffeo chart.smoothJ
    chart.positiveJ chart.metric (isOpen_almostFlatStrip L R) stripW into
  -- the base circle
  have levelPoint (s : ℝ) : polarParameterCLM (0,s)∈W :=
    chart.band _ (by rw [polarParameterCLM_re]) (by rw [polarParameterCLM_re]; exact positiveR.le)
  have densityLine (s : ℝ) : J (polarParameterCLM (0,s))=
      almostFlatScalePolarDensity g y (polarParameterCLM (r₁,θ₁+s)) := by
    rw [chart.density _ (levelPoint s),polarParameterCLM_re,polarParameterCLM_im,add_zero]
  have radialLine (s : ℝ) : radialPartial J (polarParameterCLM (0,s))=
      radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r₁,θ₁+s)) := by
    rw [chart.radial _ (levelPoint s),polarParameterCLM_re,polarParameterCLM_im,add_zero]
  have endpoint : θ₁+L=θ₂ := by rw [hL]; ring
  have lengthEq : almostFlatLevelLength J 0 L 0=1*m₁*r₁ := by
    unfold almostFlatLevelLength
    simp_rw [densityLine]
    rw [intervalIntegral.integral_comp_add_left
      (fun θ => almostFlatScalePolarDensity g y (polarParameterCLM (r₁,θ))) θ₁,add_zero,endpoint,
      length,one_mul]
  have turningEq : almostFlatLevelCurvature J 0 L 0≤C₀*m₁ := by
    unfold almostFlatLevelCurvature
    simp_rw [radialLine]
    rw [intervalIntegral.integral_comp_add_left
      (fun θ => radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r₁,θ))) θ₁,
      add_zero,endpoint]
    exact turning
  have geodesic (s : ℝ) (_ : s∈Icc 0 L) :
      J (polarParameterCLM (0,s))≤2*r₁*radialPartial J (polarParameterCLM (0,s)) := by
    have bound := chart.geodesic _ (levelPoint s)
    rw [polarParameterCLM_re,add_zero] at bound
    have positive := chart.positiveJ (polarParameterCLM (0,s))
    have slope : 0<radialPartial J (polarParameterCLM (0,s)) := by
      by_contra nonpositiveSlope
      push Not at nonpositiveSlope
      nlinarith
    nlinarith
  have base (s : ℝ) (_ : s∈Icc 0 L) :
      ‖coordinateToEuclidean ((Y ∘ Φ) (polarParameterCLM (0,s)))‖≤2*r₁ := by
    have bound := almost_flat_scale_polar_extrinsic g smooth isometric y domain positiveR₁.le
      (by linarith : r₁<2*r₁+R) (θ₁+s)
    rw [origin,map_zero,sub_zero] at bound
    have value : (Y ∘ Φ) (polarParameterCLM (0,s))=Y (almostFlatScalePolarPoint g y r₁ (θ₁+s)) := by
      simp only [Function.comp_apply,pointΦ,polarParameterCLM_re,polarParameterCLM_im,add_zero]
    rw [value]
    linarith
  -- the core
  rw [hR] at fermi potentialBound stability
  obtain ⟨T,Ψc,u,α,graph,location⟩ := core (Y ∘ Φ) J W r₁ L positiveR₁ positiveL fermi lengthEq
    geodesic turningEq base potentialBound stability
  rw [←hR] at location
  -- restriction to the annulus `Ω₁ r₁ < r < ω₀ Ω₁ r₁`
  have positiveInner : 0<Ω₁*r₁ := mul_pos positiveΩ positiveR₁
  have subRegion : almostFlatLogRegion (Ω₁*r₁) (ω₀*Ω₁*r₁) α N⊆
      almostFlatLogRegion (Ω₁*r₁/2) (2*ω₀*Ω₁*r₁) α N := by
    intro w hw
    have positiveOuter : 0<ω₀*Ω₁*r₁ := by positivity
    have l1 : Real.log (Ω₁*r₁/2)<Real.log (Ω₁*r₁) :=
      Real.log_lt_log (by positivity) (by linarith)
    have l2 : Real.log (ω₀*Ω₁*r₁)<Real.log (2*ω₀*Ω₁*r₁) :=
      Real.log_lt_log positiveOuter (by linarith)
    exact ⟨l1.trans hw.1,hw.2.1.trans l2,hw.2.2.1,hw.2.2.2⟩
  have inW (w : ℂ) (hw : w∈almostFlatLogRegion (Ω₁*r₁) (ω₀*Ω₁*r₁) α N) : Ψc w∈W :=
    stripW (location w (subRegion hw)).1
  refine ⟨T,Φ ∘ Ψc,u,α,⟨graph.orthogonal,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · apply ContinuousOn.comp (t := W) ?_ (graph.continuous.mono subRegion) inW
    intro z hz
    exact (chart.diffeo ⟨z,hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  · intro w hw
    exact graph.graph w (subRegion hw)
  · intro w hw
    exact graph.smooth w (subRegion hw)
  · intro w hw
    exact graph.minimal w (subRegion hw)
  · intro w hw
    have h := graph.gradient w (subRegion hw)
    nlinarith [mul_nonneg (sq_nonneg ε) (Real.exp_pos (2*w.re)).le]
  · intro w hw
    have h := graph.curvature w (subRegion hw)
    rw [scaleEq _ (inW w hw)] at h
    show Real.sqrt 2*surfaceCurvatureScale Y (Φ (Ψc w))*Real.exp w.re≤ε
    linarith
  · intro w hw
    have inside := (location w (subRegion hw)).1
    exact ⟨r₁+(Ψc w).re,⟨by linarith [inside.1],by linarith [inside.2.1]⟩,θ₁+(Ψc w).im,
      ⟨by linarith [inside.2.2.1],by linarith [inside.2.2.2,hL]⟩,rfl⟩
  · -- the distance witness, just outside the inner circle
    let w₀ : ℂ := ⟨Real.log (3*(Ω₁*r₁)/2),α+Real.pi⟩
    have castN : (1:ℝ)≤N := Nat.one_le_cast.mpr positiveN
    have member : w₀∈almostFlatLogRegion (Ω₁*r₁) (ω₀*Ω₁*r₁) α N := by
      refine ⟨Real.log_lt_log positiveInner (by linarith),Real.log_lt_log (by positivity) ?_,
        by simp only [w₀]; linarith [Real.pi_pos],by simp only [w₀]; nlinarith [Real.pi_pos]⟩
      have : 3*(Ω₁*r₁)/2<ω₀*(Ω₁*r₁) := by nlinarith
      linarith [this]
    obtain ⟨inside,reBound⟩ := location w₀ (subRegion member)
    have expValue : Real.exp w₀.re=3*(Ω₁*r₁)/2 := Real.exp_log (by positivity)
    rw [expValue] at reBound
    refine ⟨w₀,member,θ₁+(Ψc w₀).im,⟨by linarith [inside.2.2.1],by linarith [inside.2.2.2,hL]⟩,?_⟩
    have distance := almost_flat_scale_polar_radial_distance g y domain positiveR₁.le inside.1.le
      (by linarith [inside.2.1]) (θ₁+(Ψc w₀).im)
    refine lt_of_le_of_lt distance ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
    linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_scale_half_stable_potential
#print axioms TwoAxisHelicoid.almost_flat_scale_half_stable_graph
