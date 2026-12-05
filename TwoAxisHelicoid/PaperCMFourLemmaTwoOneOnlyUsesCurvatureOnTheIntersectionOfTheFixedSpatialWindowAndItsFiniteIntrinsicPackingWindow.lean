import TwoAxisHelicoid.CM4LemmaII21
import TwoAxisHelicoid.PaperIntrinsicSeparatorBoundaryDistance
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section LocalCurvatureControl

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace


/-- In the CM IV packing proof all selected centers belong to the spatial test ball. The curvature bound is needed only on a fixed spatial neighborhood of these centers, with a radius independent of the curvature bound. -/
theorem cm4_chord_arc_with_curvature_control_only_on_the_intersection_of_the_spatial_and_intrinsic_packing_windows
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (hM : M ≃ₜ ℂ)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p₀ : M) {K₀ R₀ : ℝ} (hK₀ : 0 < K₀) (hR₀ : 0 < R₀)
    (compact : IsCompact {q | riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀)})
    (proper : ∀ q, riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) →
      IsClosed (range Y ∩ closedBall (Y q) (2 * cm4LemmaII21StabRadius R₀)))
    (curv : ∀ q, riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) → dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p₀)) ≤ R₀+2*cm4LemmaII21StabRadius R₀ →
      surfaceCurvatureScale Y q ≤ K₀) :
    ∀ q ∈ connectedComponentIn ((coordinateToEuclidean ∘ Y) ⁻¹'
      ball (coordinateToEuclidean (Y p₀)) R₀) p₀,
      riemannianEDistOf g p₀ q < ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) := by
  classical
  let instMetric : MetricSpace M := intrinsicSurfaceMetric g
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  set C_hs : ℝ := cm4HalfStableFactor with hChs_def
  set R_s : ℝ := cm4LemmaII21StabRadius R₀ with hRs_def
  set C₀ : ℝ := cm4LemmaII21CurvBudget K₀ R₀ with hC₀_def
  set ε_p : ℝ := cm4LemmaII21PackEps K₀ R₀ with hεp_def
  set n : ℕ := thinSlabPackingCard R₀ ε_p with hn_def
  set R₁ : ℝ := cm4LemmaII21Radius K₀ R₀ with hR₁_def
  have hChs_ge : 288048 ≤ C_hs := cm4HalfStableFactor_gt_288048
  have hRs_pos : 0 < R_s := cm4LemmaII21StabRadius_pos hR₀
  have h2Rs : 2 * R_s = C_hs * R₀ := by rw [hRs_def, hChs_def]; unfold cm4LemmaII21StabRadius; ring
  have hεp_pos : 0 < ε_p := cm4LemmaII21PackEps_pos K₀ hR₀
  have hR₁_pos : 0 < R₁ := cm4LemmaII21Radius_pos K₀ hR₀
  have hR₁_eq : R₁ = (3 * (n : ℝ) + 2) * C_hs * R₀ := by
    rw [hR₁_def, hn_def, hεp_def, hChs_def]; rfl
  have hdist_edist : ∀ a b : M, ENNReal.ofReal (dist a b) = riemannianEDistOf g a b := fun a b => by
    rw [← edist_dist, intrinsicSurfaceMetric_edist]
  have hdist_eq_toReal : ∀ a b : M, dist a b = (riemannianEDistOf g a b).toReal := fun a b => by
    rw [← hdist_edist a b, ENNReal.toReal_ofReal dist_nonneg]
  -- Path-connectedness of `U := connectedComponentIn (X ⁻¹' ball (X p₀) R₀) p₀` via `hM : M ≃ₜ ℂ`.
  let W : Set M := X ⁻¹' ball (X p₀) R₀
  have hWopen : IsOpen W := isOpen_ball.preimage (coordinateToEuclidean.continuous.comp embedded.continuous)
  have hp₀W : p₀ ∈ W := mem_ball_self hR₀
  let U : Set M := connectedComponentIn W p₀
  have hUconn : IsConnected U := ⟨⟨p₀, mem_connectedComponentIn hp₀W⟩, isPreconnected_connectedComponentIn⟩
  have hUsub : U ⊆ W := connectedComponentIn_subset W p₀
  have hUopen : IsOpen U := by
    have hVopen : IsOpen (hM '' W) := hM.isOpenMap W hWopen
    have himg : hM '' U = connectedComponentIn (hM '' W) (hM p₀) :=
      Homeomorph.image_connectedComponentIn hM hp₀W
    have hcomp_open : IsOpen (connectedComponentIn (hM '' W) (hM p₀)) :=
      hVopen.connectedComponentIn
    have hpre : U = hM ⁻¹' (hM '' U) := (hM.injective.preimage_image U).symm
    rw [hpre, himg]
    exact hcomp_open.preimage hM.continuous
  intro q hqU
  by_contra hnotlt
  have hge : ENNReal.ofReal R₁ ≤ riemannianEDistOf g p₀ q := not_lt.mp hnotlt
  have hdist_q : R₁ ≤ dist p₀ q := by
    rw [← hdist_edist] at hge
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hge
  -- Connect `p₀` to `q` by a continuous curve `γ : Icc 0 1 → U` via `hM : M ≃ₜ ℂ`.
  have hU_path : IsPathConnected (hM '' U) :=
    (hM.isOpenMap U hUopen).isConnected_iff_isPathConnected.mp (hUconn.image hM hM.continuous.continuousOn)
  obtain ⟨γC, hγC⟩ := hU_path.joinedIn (hM p₀) ⟨p₀, mem_connectedComponentIn hp₀W, rfl⟩
    (hM q) ⟨q, hqU, rfl⟩
  let σ : ℝ → M := fun t => hM.symm (γC (projIcc 0 1 zero_le_one t))
  have hσ_cont : Continuous σ :=
    hM.symm.continuous.comp (γC.continuous.comp continuous_projIcc)
  have hσ0 : σ 0 = p₀ := by
    simp [σ, projIcc_left, γC.source]
  have hσ1 : σ 1 = q := by
    simp [σ, projIcc_right, γC.target]
  have hσU : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U := by
    intro t ht
    have hmem : γC (projIcc 0 1 zero_le_one t) ∈ hM '' U := hγC _
    obtain ⟨m, hmU, hmeq⟩ := hmem
    have : σ t = m := by dsimp [σ]; rw [← hmeq, hM.symm_apply_apply]
    rwa [this]
  have hσBall : ∀ t ∈ Icc (0 : ℝ) 1, X (σ t) ∈ ball (X p₀) R₀ :=
    fun t ht => hUsub (hσU t ht)
  -- Pick `n` points `z_i = σ(t_i)` at intrinsic distances `d_i = (3i + 1) C_hs R₀` from `p₀`.
  let dVal : Fin n → ℝ := fun i => (3 * (i.1 : ℝ) + 1) * C_hs * R₀
  have hdVal_bounds : ∀ i : Fin n, 0 < dVal i ∧ dVal i + C_hs * R₀ ≤ R₁ := by
    intro i
    have hi_lt : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
    have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
    constructor
    · dsimp [dVal]; positivity
    · dsimp [dVal]; rw [hR₁_eq]; nlinarith only [hi_lt, hChs_pos]
  have hex_ti : ∀ i : Fin n, ∃ t ∈ Icc (0 : ℝ) 1, dist p₀ (σ t) = dVal i := by
    intro i
    have hcont : ContinuousOn (fun t => dist p₀ (σ t)) (Icc 0 1) :=
      (continuous_const.dist hσ_cont).continuousOn
    have hmem : dVal i ∈ Icc (dist p₀ (σ 0)) (dist p₀ (σ 1)) := by
      rw [hσ0, hσ1, dist_self]
      have ⟨hpos, hle⟩ := hdVal_bounds i
      have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
      exact ⟨hpos.le, by linarith only [hle, hdist_q, hChs_pos]⟩
    exact intermediate_value_Icc zero_le_one hcont hmem
  choose t_pt ht_mem ht_dist using hex_ti
  let z : Fin n → M := fun i => σ (t_pt i)
  -- Pigeonhole packing in `ball (X p₀) R₀ ⊂ SurfaceEuclideanSpace` yields `i₁ ≠ i₂` with `dist (X z_{i₁}) (X z_{i₂}) < ε_p`.
  obtain ⟨i₁, i₂, hne, hclose⟩ := thin_slab_euclidean_packing_pigeonhole hR₀ hεp_pos
    (fun i => X (z i)) (fun i => hσBall (t_pt i) (ht_mem i))
  -- Intrinsic separation `4 * R_s ≤ d_g(z i₁, z i₂)`.
  have hfar : ENNReal.ofReal (4 * R_s) ≤ riemannianEDistOf g (z i₁) (z i₂) := by
    rw [← hdist_edist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
    have hdiff : 3 * C_hs * R₀ ≤ |dVal i₁ - dVal i₂| := by
      have hne_nat : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have h1 : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast hlt
        have h2 : 3 * C_hs * R₀ ≤ dVal i₂ - dVal i₁ := by dsimp [dVal]; nlinarith only [h1, hChs_pos]
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [h2, hChs_pos])]
        exact h2
      · have h1 : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast hgt
        have h2 : 3 * C_hs * R₀ ≤ dVal i₁ - dVal i₂ := by dsimp [dVal]; nlinarith only [h1, hChs_pos]
        rw [abs_of_nonneg (by linarith only [h2, hChs_pos])]
        exact h2
    have htri1 := dist_triangle p₀ (z i₁) (z i₂)
    have htri2 := dist_triangle p₀ (z i₂) (z i₁)
    rw [dist_comm (z i₂) (z i₁)] at htri2
    have hle_abs : |dist p₀ (z i₁) - dist p₀ (z i₂)| ≤ dist (z i₁) (z i₂) :=
      abs_sub_le_iff.mpr ⟨by linarith only [htri2], by linarith only [htri1]⟩
    rw [ht_dist i₁, ht_dist i₂] at hle_abs
    linarith only [hdiff, hle_abs, h2Rs, hChs_pos]
  -- Helper: `ℬ̄_{2 R_s}(z i) ⊆ ℬ̄_{R₁}(p₀)` for any `i`, giving compactness, properness, and curvature bound.
  have hBallSub : ∀ i : Fin n,
      {x | riemannianEDistOf g (z i) x ≤ ENNReal.ofReal (2 * R_s)} ⊆
        {x | riemannianEDistOf g p₀ x ≤ ENNReal.ofReal R₁} := by
    intro i x hx
    have htri := riemannianEDistOf_triangle g p₀ (z i) x
    have h1 : riemannianEDistOf g p₀ (z i) = ENNReal.ofReal (dVal i) := by
      rw [← hdist_edist, ht_dist i]
    have hle := htri.trans (add_le_add (le_of_eq h1) hx)
    rw [← ENNReal.ofReal_add (hdVal_bounds i).1.le (by positivity), h2Rs] at hle
    exact hle.trans (ENNReal.ofReal_le_ofReal (hdVal_bounds i).2)
  have hCompZ : ∀ i : Fin n, IsCompact {x | riemannianEDistOf g (z i) x ≤ ENNReal.ofReal (2 * R_s)} :=
    fun i => compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g (z i) (by positivity))
      (hBallSub i)
  have hPropZ : ∀ i : Fin n, IsClosed (range Y ∩ closedBall (Y (z i)) (2 * R_s)) := fun i =>
    proper (z i) (hBallSub i (by
      show riemannianEDistOf g (z i) (z i) ≤ ENNReal.ofReal (2 * R_s)
      rw [riemannianEDistOf_self]; exact bot_le))
  have hCurvZ : ∀ i : Fin n, ∀ x, riemannianEDistOf g (z i) x ≤ ENNReal.ofReal (2 * R_s) →
      -2 * surfaceGaussianCurvature g x ≤ C₀ / R_s ^ 2 := by
    intro i x hx
    have near : dist (X (z i)) (X x) ≤ 2*R_s := by
      have chord := (Paper.isometric_immersion_edist_le_pullback g (coordinateToEuclidean.contMDiff.comp smoothY) (fun q v=>isometric q v v) (z i) x).trans hx
      rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at chord
      exact chord
    have inBall := mem_ball.mp (hσBall (t_pt i) (ht_mem i))
    change dist (X (z i)) (X p₀)<R₀ at inBall
    have hκ : surfaceCurvatureScale Y x ≤ K₀ := curv x (hBallSub i hx) (by
      change dist (X x) (X p₀) ≤ R₀+2*R_s
      linarith only [dist_triangle (X x) (X (z i)) (X p₀),dist_comm (X x) (X (z i)),near,inBall])
    have hK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal x
    have hsq : surfaceCurvatureScale Y x ^ 2 ≤ K₀ ^ 2 :=
      pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative Y x) hκ 2
    have hC₀_eq : C₀ / R_s ^ 2 = 2 * K₀ ^ 2 := by
      rw [hC₀_def]; unfold cm4LemmaII21CurvBudget; rw [← hRs_def]; field_simp [hRs_pos.ne']
    rw [hC₀_eq]
    linarith only [hK, hsq]
  -- Same-surface CM II Corollary 2.13 gives `½`-stability on `ℬ_{R_s}(z i₁)`.
  have hCloseNorm : ‖X (z i₂) - X (z i₁)‖ ≤ cm4Cor213HalfEpsilon C₀ * R_s := by
    rw [← dist_eq_norm, dist_comm]
    exact hclose.le
  have hHalfStable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | riemannianEDistOf g (z i₁) x < ENNReal.ofReal R_s} →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f :=
    fun _ hf hc hs => cm4_same_surface_cor213_half_stable g embedded smoothY isometric regular
      minimal conformalAtlas hM continuousN unit perpendicular (z i₁) (z i₂) hRs_pos hfar
      (hCompZ i₁) (hCompZ i₂) (hPropZ i₁) (hPropZ i₂) (hCurvZ i₁) (hCurvZ i₂) hCloseNorm hf hc hs
  -- Apply IVT along `σ` on `[0, t_pt i₁]` to find `w = σ(t*) ∈ U` with `d_g(z i₁, w) = 5 * R₀`.
  have h5_le_d : 5 * R₀ ≤ dist (z i₁) (σ 0) := by
    rw [hσ0, dist_comm, ht_dist i₁]
    have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
    have hge1 : C_hs * R₀ ≤ dVal i₁ := by
      dsimp [dVal]
      have : (0 : ℝ) ≤ (i₁.1 : ℝ) := Nat.cast_nonneg _
      nlinarith only [this, hChs_pos]
    nlinarith only [hge1, hChs_ge, hR₀]
  have hcont_z : ContinuousOn (fun t => dist (z i₁) (σ t)) (Icc 0 (t_pt i₁)) :=
    (continuous_const.dist hσ_cont).continuousOn
  have h5_mem : 5 * R₀ ∈ Icc (dist (z i₁) (σ (t_pt i₁))) (dist (z i₁) (σ 0)) := by
    change 5 * R₀ ∈ Icc (dist (z i₁) (z i₁)) (dist (z i₁) (σ 0))
    rw [dist_self]
    exact ⟨by positivity, h5_le_d⟩
  obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ :=
    intermediate_value_Icc' (ht_mem i₁).1 hcont_z h5_mem
  have ht_star_Icc : t_star ∈ Icc (0 : ℝ) 1 := ⟨ht_star_mem.1, ht_star_mem.2.trans (ht_mem i₁).2⟩
  -- Lower bound `4 * R₀ < dist (X (σ t_star)) (X (z i₁))` from `cm4_half_stable_boundary_sphere_separation`.
  have hCompHalf : IsCompact {x | riemannianEDistOf g (z i₁) x ≤ ENNReal.ofReal R_s} :=
    (hCompZ i₁).of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g (z i₁) hRs_pos.le)
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRs_pos]))
  have hProp60 : IsClosed (range Y ∩ closedBall (Y (z i₁)) (60 * R₀)) := by
    have hsub : closedBall (Y (z i₁)) (60 * R₀) ⊆ closedBall (Y (z i₁)) (2 * R_s) :=
      closedBall_subset_closedBall (by rw [h2Rs]; nlinarith only [hChs_ge, hR₀])
    have heq : range Y ∩ closedBall (Y (z i₁)) (60 * R₀) =
        (range Y ∩ closedBall (Y (z i₁)) (2 * R_s)) ∩ closedBall (Y (z i₁)) (60 * R₀) := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hsub h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [heq]; exact (hPropZ i₁).inter isClosed_closedBall
  have hw_edist : riemannianEDistOf g (z i₁) (σ t_star) = ENNReal.ofReal (5 * R₀) := by
    change dist (z i₁) (σ t_star) = 5 * R₀ at ht_star_eq
    rw [← hdist_edist, ht_star_eq]
  have hgt4 := cm4_half_stable_boundary_sphere_separation g embedded smoothY isometric regular
    minimal continuousN unit perpendicular (z i₁) hR₀ hCompHalf hProp60 hHalfStable hw_edist
  -- Upper bound `dist (X (σ t_star)) (X (z i₁)) < 2 * R₀` since both lie in `ball (X p₀) R₀`.
  have hlt1 : dist (X (σ t_star)) (X p₀) < R₀ := mem_ball.mp (hσBall t_star ht_star_Icc)
  have hlt2 : dist (X (z i₁)) (X p₀) < R₀ := mem_ball.mp (hσBall (t_pt i₁) (ht_mem i₁))
  have htriX := dist_triangle (X (σ t_star)) (X p₀) (X (z i₁))
  rw [dist_comm (X p₀) (X (z i₁))] at htriX
  change 4 * R₀ < dist (X (σ t_star)) (X (z i₁)) at hgt4
  linarith only [hgt4, htriX, hlt1, hlt2, hR₀]
end LocalCurvatureControl
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.cm4_chord_arc_with_curvature_control_only_on_the_intersection_of_the_spatial_and_intrinsic_packing_windows
