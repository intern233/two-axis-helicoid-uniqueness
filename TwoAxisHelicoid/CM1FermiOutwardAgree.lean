import TwoAxisHelicoid.CM1CompleteFermiPlane
import TwoAxisHelicoid.ParameterDiskMinPrincipleWitness
import TwoAxisHelicoid.ParamDiskSheetSeparationArc
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.Naturality.OpenSubtype

/-!
# Zero-Gauss–Bonnet Non-Return of Outward Normal Geodesics on a Conformal `K ≤ 0` Disk

Proves CM I `(II.0.23)` (outward normal geodesic non-return) on a regular conformal `K ≤ 0`
disk `(cm1OpenDisk 1, g, Y)` inside any crosscut Jordan domain `W = param_disk_minp_inside C_big`
with zero Gauss–Bonnet:

1. `cm1_expMap_eq_of_agree_on_openDisk`: when a completed metric `gtilde` on `cm1OpenDisk rb`
   (`0 < ra < rb < 1`) agrees identically with `g` on `ball (0 : ℂ) ra`, any `g`-geodesic
   `t ↦ expMap g p (t • v)` staying inside `ball (0 : ℂ) ra` for `t ∈ [0, t₁]` agrees identically
   with `t ↦ expMap gtilde p_rb (t • v)` on `[0, t₁]`.
2. `cm1_second_deriv_nonpos_of_isLocalMax`: 1D second-derivative test at an interior local maximum.
3. `cm1_no_normal_geodesic_return_on_disk`: given a smooth unit-speed curve `γ` (`AlmostFlatNormalCurve`)
   with strictly positive geodesic curvature `k_g > 0` lying on the boundary `C_big` of a Jordan
   domain `W = param_disk_minp_inside C_big` whose `-ν` side enters `param_disk_minp_outside C_big`,
   no outward normal geodesic `σ(t) = expMap g (γ s₀) (t • ν(s₀))` entering `W` on `(0, t₁)` can
   return to `γ(s₁)` (`s₁ ∈ (a, b)`).

Proof outline:
- Pick `0 < ra < rb < 1` with `γ([a, b]) ∪ σ([0, t₁]) ⊆ ball (0 : ℂ) ra` and complete `(g, ball 0 1)`
  to `(gtilde, cm1OpenDisk rb)` via `cm1_conformal_disk_complete_nonpositive`.
- By `cm1_expMap_eq_of_agree_on_openDisk` and global injectivity of `framedExpMap gtilde`, `σ` is
  injective on `[0, t₁]` and `s₁ ≠ s₀`.
- Form the Jordan curve `C = γ([s_lo, s_hi]) ∪ σ([0, t₁]) ⊆ closure W`, so
  `param_disk_minp_outside C_big ⊆ param_disk_minp_outside C`.
- Build the global Fermi diffeomorphism `Φ : ℂ ≃ₘ cm1OpenDisk rb` along the complete `gtilde`-geodesic
  extension of `σ`, oriented so `u(s) = (Φ⁻¹(γ(s))).re` takes positive values on `(s_lo, s_hi)`.
- Maximize `u` at `s* ∈ (s_lo, s_hi)` (`u(s*) > 0`, `u'(s*) = 0`, `u''(s*) ≤ 0`).
- Push forward the rightward Fermi ray `{ζ(s*) + τ · 1 : τ > 0}` by `Φ`: it misses `C` and escapes
  the compact `closure (inside C)`, hence lies in `outside C`.
- Since `γ'(s*) ⟂ ∂_u Φ(ζ(s*))`, either `ν(s*) = +∂_u Φ` (putting BOTH sides of `γ` at `s*` in
  `outside C`, contradicting `param_disk_minp_local_sides`) or `ν(s*) = -∂_u Φ` (giving
  `k_g(s*) ≤ 0` via `cm1_fermi_max_u_curvature_nonpos`, contradicting `k_g(s*) > 0`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### 1. Geodesic agreement for metrics agreeing on `ball (0 : ℂ) ra` -/

/-- On `cm1OpenDisk r`, `extChartAt 𝓘(ℝ,ℂ) a x = x.1`. -/
private theorem cm1_openDisk_extChartAt_apply {r : ℝ} (a x : cm1OpenDisk r) :
    extChartAt 𝓘(ℝ,ℂ) a x = x.1 := rfl

/-- On `cm1OpenDisk r`, `chartBasisVecFiber a i x = chartModelBasis ℂ i`. -/
private theorem cm1_openDisk_chartBasisVecFiber {r : ℝ} (a x : cm1OpenDisk r)
    (i : Fin (Module.finrank ℝ ℂ)) :
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := 𝓘(ℝ,ℂ)) a i x =
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis ℂ i := by
  let U : TopologicalSpace.Opens ℂ := cm1OpenDisk r
  let _ : Nonempty U := ⟨a⟩
  have hxU : x ∈ (chartAt ℂ a).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  change (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) (M := U)) a).symmL ℝ x
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis ℂ i) =
    DifferentialGeometry.Tensor.Coordinates.chartModelBasis ℂ i
  rw [TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ,ℂ)) hxU,
    tangentCoordChange_opens (I := 𝓘(ℝ,ℂ)) a x x (mem_univ _)]
  rw [tangentBundleCore_coordChange_achart]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
  rfl

/-- On `ball (0 : ℂ) ra`, `chartChristoffelContraction` of `gtilde` on `cm1OpenDisk rb` equals
that of `g` on `cm1OpenDisk 1` whenever `gtilde` and `g` agree on `ball (0 : ℂ) ra`. -/
private theorem cm1_openDisk_christoffel_agree {ra rb : ℝ} (hrab : ra < rb) (hrb1 : rb < 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    (gtilde : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (hagree : ∀ (x : cm1OpenDisk rb), (x : ℂ) ∈ ball (0 : ℂ) ra → ∀ v w : ℂ,
      gtilde.inner x v w = g.inner ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w)
    (a : cm1OpenDisk rb) (ha : (a : ℂ) ∈ ball (0 : ℂ) ra) (v w : ℂ) :
    chartChristoffelContraction (I := 𝓘(ℝ,ℂ)) gtilde a v w (extChartAt 𝓘(ℝ,ℂ) a a) =
      chartChristoffelContraction (I := 𝓘(ℝ,ℂ)) g
        ⟨a.1, ball_subset_ball hrb1.le a.2⟩ v w
        (extChartAt 𝓘(ℝ,ℂ) (⟨a.1, ball_subset_ball hrb1.le a.2⟩ : cm1OpenDisk 1)
          ⟨a.1, ball_subset_ball hrb1.le a.2⟩) := by
  let a1 : cm1OpenDisk 1 := ⟨a.1, ball_subset_ball hrb1.le a.2⟩
  have hgram_eq : ∀ (x : cm1OpenDisk rb) (_ : (x : ℂ) ∈ ball (0 : ℂ) ra)
      (i j : Fin (Module.finrank ℝ ℂ)),
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) gtilde a x i j =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) g a1
          ⟨x.1, ball_subset_ball hrb1.le x.2⟩ i j := by
    intro x hx i j
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      cm1_openDisk_chartBasisVecFiber, cm1_openDisk_chartBasisVecFiber,
      cm1_openDisk_chartBasisVecFiber, cm1_openDisk_chartBasisVecFiber]
    exact hagree x hx _ _
  have hgramOnE : ∀ (i j : Fin (Module.finrank ℝ ℂ)),
      chartGramOnE (I := 𝓘(ℝ,ℂ)) gtilde a i j =ᶠ[𝓝 (extChartAt 𝓘(ℝ,ℂ) a a)]
        chartGramOnE (I := 𝓘(ℝ,ℂ)) g a1 i j := by
    intro i j
    have ha_mem : extChartAt 𝓘(ℝ,ℂ) a a ∈ ball (0 : ℂ) ra := ha
    filter_upwards [isOpen_ball.mem_nhds ha_mem] with y hy
    have hyb : y ∈ ball (0 : ℂ) rb := ball_subset_ball hrab.le hy
    have hy1 : y ∈ ball (0 : ℂ) 1 := ball_subset_ball hrb1.le hyb
    have hsymm_b : (extChartAt 𝓘(ℝ,ℂ) a).symm y = ⟨y, hyb⟩ := by
      let _ : Nonempty (cm1OpenDisk rb) := ⟨a⟩
      have hsrc : (⟨y, hyb⟩ : cm1OpenDisk rb) ∈ (extChartAt 𝓘(ℝ,ℂ) a).source := by
        rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact mem_univ _
      exact (extChartAt 𝓘(ℝ,ℂ) a).left_inv hsrc
    have hsymm_1 : (extChartAt 𝓘(ℝ,ℂ) a1).symm y = ⟨y, hy1⟩ := by
      let _ : Nonempty (cm1OpenDisk 1) := ⟨a1⟩
      have hsrc : (⟨y, hy1⟩ : cm1OpenDisk 1) ∈ (extChartAt 𝓘(ℝ,ℂ) a1).source := by
        rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact mem_univ _
      exact (extChartAt 𝓘(ℝ,ℂ) a1).left_inv hsrc
    change DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) gtilde a
        ((extChartAt 𝓘(ℝ,ℂ) a).symm y) i j =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) g a1
        ((extChartAt 𝓘(ℝ,ℂ) a1).symm y) i j
    rw [hsymm_b, hsymm_1]
    exact hgram_eq ⟨y, hyb⟩ hy i j
  have hchr : ∀ i j k : Fin (Module.finrank ℝ ℂ),
      chartChristoffel (I := 𝓘(ℝ,ℂ)) gtilde a i j k (extChartAt 𝓘(ℝ,ℂ) a a) =
        chartChristoffel (I := 𝓘(ℝ,ℂ)) g a1 i j k (extChartAt 𝓘(ℝ,ℂ) a1 a1) := by
    intro i j k
    set y₀ : ℂ := extChartAt 𝓘(ℝ,ℂ) a a with hy₀
    have hy_eq : extChartAt 𝓘(ℝ,ℂ) a1 a1 = y₀ := rfl
    rw [hy_eq, chartChristoffel_def, chartChristoffel_def]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsymm_b : (extChartAt 𝓘(ℝ,ℂ) a).symm y₀ = a :=
      (extChartAt 𝓘(ℝ,ℂ) a).left_inv (mem_extChartAt_source a)
    have hsymm_1 : (extChartAt 𝓘(ℝ,ℂ) a1).symm y₀ = a1 :=
      (extChartAt 𝓘(ℝ,ℂ) a1).left_inv (mem_extChartAt_source a1)
    rw [hsymm_b, hsymm_1]
    have hmat : DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) gtilde a a =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) g a1 a1 := by
      ext p q; exact hgram_eq a ha p q
    have hinv : chartInvGramMatrix (I := 𝓘(ℝ,ℂ)) gtilde a a k l =
        chartInvGramMatrix (I := 𝓘(ℝ,ℂ)) g a1 a1 k l := by
      change (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) gtilde a a)⁻¹ k l =
        (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(ℝ,ℂ)) g a1 a1)⁻¹ k l
      rw [hmat]
    rw [hinv]
    congr 1
    have hp1 : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ℂ) i
        (chartGramOnE (I := 𝓘(ℝ,ℂ)) gtilde a l j) y₀ =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ℂ) i
        (chartGramOnE (I := 𝓘(ℝ,ℂ)) g a1 l j) y₀ := by
      change fderiv ℝ (chartGramOnE (I := 𝓘(ℝ,ℂ)) gtilde a l j) y₀ _ =
        fderiv ℝ (chartGramOnE (I := 𝓘(ℝ,ℂ)) g a1 l j) y₀ _
      rw [(hgramOnE l j).fderiv_eq]
    have hp2 : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ℂ) j
        (chartGramOnE (I := 𝓘(ℝ,ℂ)) gtilde a l i) y₀ =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ℂ) j
        (chartGramOnE (I := 𝓘(ℝ,ℂ)) g a1 l i) y₀ := by
      change fderiv ℝ (chartGramOnE (I := 𝓘(ℝ,ℂ)) gtilde a l i) y₀ _ =
        fderiv ℝ (chartGramOnE (I := 𝓘(ℝ,ℂ)) g a1 l i) y₀ _
      rw [(hgramOnE l i).fderiv_eq]
    have hp3 : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ℂ) l
        (chartGramOnE (I := 𝓘(ℝ,ℂ)) gtilde a i j) y₀ =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ℂ) l
        (chartGramOnE (I := 𝓘(ℝ,ℂ)) g a1 i j) y₀ := by
      change fderiv ℝ (chartGramOnE (I := 𝓘(ℝ,ℂ)) gtilde a i j) y₀ _ =
        fderiv ℝ (chartGramOnE (I := 𝓘(ℝ,ℂ)) g a1 i j) y₀ _
      rw [(hgramOnE i j).fderiv_eq]
    rw [hp1, hp2, hp3]
  rw [chartChristoffelContraction_def, chartChristoffelContraction_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hchr i j k]

/-- **Geodesic agreement on `ball (0 : ℂ) ra`**: if `gtilde` on `cm1OpenDisk rb` agrees with `g`
on `ball (0 : ℂ) ra` and `t ↦ expMap g p (t • v)` stays in `ball (0 : ℂ) ra` for all `t ∈ [0, t₁]`
(`0 ≤ t₁`), then `(expMap g p (t • v)).1 = (expMap gtilde p_rb (t • v)).1` on `[0, t₁]`. -/
theorem cm1_expMap_eq_of_agree_on_openDisk {ra rb : ℝ} (_hra : 0 < ra) (hrab : ra < rb) (hrb1 : rb < 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    (gtilde : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (hagree : ∀ (x : cm1OpenDisk rb), (x : ℂ) ∈ ball (0 : ℂ) ra → ∀ v w : ℂ,
      gtilde.inner x v w = g.inner ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w)
    {p : cm1OpenDisk 1} {v : ℂ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hdom : t₁ • (v : TangentSpace 𝓘(ℝ,ℂ) p) ∈ Exponential.expDomain g p)
    (hstay : ∀ t ∈ Icc (0 : ℝ) t₁,
      (Exponential.expMap g p (t • (v : TangentSpace 𝓘(ℝ,ℂ) p))).1 ∈ ball (0 : ℂ) ra) :
    ∀ t ∈ Icc (0 : ℝ) t₁,
      (Exponential.expMap g p (t • (v : TangentSpace 𝓘(ℝ,ℂ) p))).1 =
        (Exponential.expMap gtilde
          ⟨p.1, ball_subset_ball hrab.le (by
            have h0 := hstay 0 ⟨le_rfl, ht₁⟩
            have hz : (0 : ℝ) • (v : TangentSpace 𝓘(ℝ,ℂ) p) = (0 : TangentSpace 𝓘(ℝ,ℂ) p) := zero_smul ℝ _
            rw [hz, Exponential.expMap_zero] at h0; exact h0)⟩
          (t • v)).1 := by
  classical
  have hp_ra : p.1 ∈ ball (0 : ℂ) ra := by
    have h0 := hstay 0 ⟨le_rfl, ht₁⟩
    have hz : (0 : ℝ) • (v : TangentSpace 𝓘(ℝ,ℂ) p) = (0 : TangentSpace 𝓘(ℝ,ℂ) p) := zero_smul ℝ _
    rw [hz, Exponential.expMap_zero] at h0; exact h0
  let p_rb : cm1OpenDisk rb := ⟨p.1, ball_subset_ball hrab.le hp_ra⟩
  obtain ⟨γ, J, hJ_open, hJ_conn, hsubJ, ⟨f, hf_proj, hf0, hf_ic⟩, hγ_eq⟩ :=
    Exponential.exists_isGeodesicOnWithInitial_eqOn_expMap (g := g) (p := p) (v := v) hdom
  have hIcc_J : Icc (0 : ℝ) t₁ ⊆ J := by rwa [uIcc_of_le ht₁] at hsubJ
  -- Open neighborhood `J'` of `[0, t₁]` inside `J` where `(f t).proj.1 ∈ ball 0 ra`.
  have hf_cont : ContinuousOn (fun t => ((f t).proj : ℂ)) J := by
    intro t ht
    have h1 : ContinuousAt f t := (hf_ic t ht).1.continuousAt (hJ_open.mem_nhds ht)
    have hproj : Continuous (fun q : TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk 1) => q.proj) :=
      (contMDiff_proj (n := ∞) (IB := 𝓘(ℝ,ℂ)) (B := cm1OpenDisk 1) (TangentSpace 𝓘(ℝ,ℂ))).continuous
    exact ((continuous_subtype_val.comp hproj).continuousAt.comp h1).continuousWithinAt
  have hopen_pre : IsOpen (J ∩ (fun t => ((f t).proj : ℂ)) ⁻¹' ball (0 : ℂ) ra) :=
    hf_cont.isOpen_inter_preimage hJ_open isOpen_ball
  have hIcc_pre : Icc (0 : ℝ) t₁ ⊆ J ∩ (fun t => ((f t).proj : ℂ)) ⁻¹' ball (0 : ℂ) ra := by
    intro t ht
    refine ⟨hIcc_J ht, ?_⟩
    change ((f t).proj : ℂ) ∈ ball (0 : ℂ) ra
    rw [hf_proj t, hγ_eq (hIcc_J ht)]
    exact hstay t ht
  obtain ⟨δ, hδ_pos, hδ_sub⟩ : ∃ δ > 0,
      Ioo (-δ) (t₁ + δ) ⊆ J ∩ (fun t => ((f t).proj : ℂ)) ⁻¹' ball (0 : ℂ) ra := by
    obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hopen_pre hIcc_pre
    refine ⟨δ, hδ, fun t ht => hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    by_cases ht0 : t < 0
    · exact ⟨0, ⟨le_rfl, ht₁⟩, by rw [Real.dist_eq, sub_zero, abs_of_neg ht0]; linarith [ht.1]⟩
    · by_cases ht2 : t₁ < t
      · exact ⟨t₁, ⟨ht₁, le_rfl⟩, by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht2)]; linarith [ht.2]⟩
      · exact ⟨t, ⟨not_lt.mp ht0, not_lt.mp ht2⟩, by rw [dist_self]; exact hδ⟩
  let J' : Set ℝ := Ioo (-δ) (t₁ + δ)
  have hJ'_open : IsOpen J' := isOpen_Ioo
  have hJ'_conn : IsPreconnected J' := isPreconnected_Ioo
  have h0J' : (0 : ℝ) ∈ J' := ⟨by linarith, by linarith⟩
  have hIcc_J' : Icc (0 : ℝ) t₁ ⊆ J' := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Lift `f` to `f_rb : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb)` agreeing on `J'`.
  let f_rb : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb) := fun t =>
    if h : ((f t).proj : ℂ) ∈ ball (0 : ℂ) rb then
      TotalSpace.mk' ℂ ⟨((f t).proj : ℂ), h⟩ (f t).snd
    else
      TotalSpace.mk' ℂ p_rb 0
  have hf_rb_val : ∀ t ∈ J', (f_rb t).proj.1 = (f t).proj.1 ∧ (f_rb t).snd = (f t).snd := by
    intro t ht
    have hmem : ((f t).proj : ℂ) ∈ ball (0 : ℂ) rb := ball_subset_ball hrab.le (hδ_sub ht).2
    have hdef : f_rb t = TotalSpace.mk' ℂ ⟨((f t).proj : ℂ), hmem⟩ (f t).snd := by
      simp only [f_rb, hmem, dite_true]
    rw [hdef]; exact ⟨rfl, rfl⟩
  have hf_rb0 : f_rb 0 = TotalSpace.mk' ℂ p_rb v := by
    have hmem : ((f 0).proj : ℂ) ∈ ball (0 : ℂ) rb := ball_subset_ball hrab.le (hδ_sub h0J').2
    have hdef : f_rb 0 = TotalSpace.mk' ℂ ⟨((f 0).proj : ℂ), hmem⟩ (f 0).snd := by
      simp only [f_rb, hmem, dite_true]
    rw [hdef]
    refine TotalSpace.ext ?_ ?_
    · apply Subtype.ext; change ((f 0).proj : ℂ) = p.1; rw [hf0]
    · have h2 : (f 0).snd = v := by rw [hf0]
      exact heq_of_eq h2
  -- Show `IsMIntegralCurveOn f_rb (geodesicVectorField gtilde) J'`.
  have hf_rb_ic : IsMIntegralCurveOn f_rb (geodesicVectorField (I := 𝓘(ℝ,ℂ)) gtilde) J' := by
    intro t ht
    have ht_nhds : J' ∈ 𝓝 t := hJ'_open.mem_nhds ht
    have ht_J : t ∈ J := (hδ_sub ht).1
    have hft_ra : ((f t).proj : ℂ) ∈ ball (0 : ℂ) ra := (hδ_sub ht).2
    have hic_g := (hf_ic t ht_J).hasMFDerivAt (hJ_open.mem_nhds ht_J)
    -- Compare via `extChartAt 𝓘(ℝ,ℂ).tangent`: both charts map `⟨x, w⟩` to `(x.1, w) : ℂ × ℂ`!
    have h_tangent_map : ∀ (r : ℝ) (q₀ q : TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk r)),
        extChartAt 𝓘(ℝ,ℂ).tangent q₀ q = ((q.proj : ℂ), (q.snd : ℂ)) := by
      intro r q₀ q
      have h1 : (extChartAt 𝓘(ℝ,ℂ).tangent q₀ q).1 = (q.proj : ℂ) := by
        rw [FiberBundle.extChartAt (E := TangentSpace 𝓘(ℝ,ℂ)) (F := ℂ) (HB := ℂ) (IB := 𝓘(ℝ,ℂ)) q₀]
        rfl
      have h2 : (extChartAt 𝓘(ℝ,ℂ).tangent q₀ q).2 = (q.snd : ℂ) := by
        let _ : Nonempty (cm1OpenDisk r) := ⟨q₀.proj⟩
        rw [FiberBundle.extChartAt (E := TangentSpace 𝓘(ℝ,ℂ)) (F := ℂ) (HB := ℂ) (IB := 𝓘(ℝ,ℂ)) q₀]
        change (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) (M := cm1OpenDisk r)) q₀.proj q).2 = (q.snd : ℂ)
        rw [TangentBundle.trivializationAt_apply]
        change (tangentBundleCore 𝓘(ℝ,ℂ) (cm1OpenDisk r)).coordChange
          (achart ℂ q.proj) (achart ℂ q₀.proj) q.proj q.snd = q.snd
        rw [tangentCoordChange_opens (I := 𝓘(ℝ,ℂ)) q.proj q₀.proj q.proj (mem_univ _),
          tangentBundleCore_coordChange_achart]
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
          Function.comp_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
        rfl
      exact Prod.ext h1 h2
    have hvec_eq : (geodesicVectorField (I := 𝓘(ℝ,ℂ)) gtilde (f_rb t) : ℂ × ℂ) =
        (geodesicVectorField (I := 𝓘(ℝ,ℂ)) g (f t) : ℂ × ℂ) := by
      rw [geodesicVectorField_def, geodesicVectorField_def]
      obtain ⟨hp_eq, hs_eq⟩ := hf_rb_val t ht
      have hp_ra' : ((f_rb t).proj : ℂ) ∈ ball (0 : ℂ) ra := hp_eq.symm ▸ hft_ra
      have hchr := cm1_openDisk_christoffel_agree hrab hrb1 g gtilde hagree (f_rb t).proj hp_ra'
        (f_rb t).snd (f_rb t).snd
      have hproj_eq : (⟨((f_rb t).proj : ℂ), ball_subset_ball hrb1.le (f_rb t).proj.2⟩ : cm1OpenDisk 1) =
          (f t).proj := Subtype.ext hp_eq
      refine Prod.ext hs_eq ?_
      have hchr2 : chartChristoffelContraction (I := 𝓘(ℝ,ℂ)) gtilde (f_rb t).proj (f_rb t).snd (f_rb t).snd
          (extChartAt 𝓘(ℝ,ℂ) (f_rb t).proj (f_rb t).proj) =
          chartChristoffelContraction (I := 𝓘(ℝ,ℂ)) g (f t).proj (f t).snd (f t).snd
            (extChartAt 𝓘(ℝ,ℂ) (f t).proj (f t).proj) := by
        rw [hchr, hs_eq]
        generalize (⟨((f_rb t).proj : ℂ), ball_subset_ball hrb1.le (f_rb t).proj.2⟩ : cm1OpenDisk 1) = a1 at hproj_eq ⊢
        rw [hproj_eq]
      exact congrArg Neg.neg hchr2
    have hev_chart : (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t) (f_rb τ)) =ᶠ[𝓝 t]
        fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ) := by
      filter_upwards [ht_nhds] with τ hτ
      rw [h_tangent_map rb (f_rb t) (f_rb τ), h_tangent_map 1 (f t) (f τ)]
      exact Prod.ext (hf_rb_val τ hτ).1 (hf_rb_val τ hτ).2
    have hcont_rb : ContinuousAt f_rb t := by
      have hcont_g : ContinuousAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ)) t :=
        ((continuousAt_extChartAt (I := 𝓘(ℝ,ℂ).tangent) (f t)).comp
          ((hf_ic t ht_J).1.continuousAt (hJ_open.mem_nhds ht_J)))
      have hcont_c : ContinuousAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t) (f_rb τ)) t :=
        hcont_g.congr hev_chart.symm
      have hsymm_cont : ContinuousAt (extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t)).symm
          (extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t) (f_rb t)) :=
        continuousAt_extChartAt_symm (I := 𝓘(ℝ,ℂ).tangent) (f_rb t)
      have hev_inv : f_rb =ᶠ[𝓝 t] fun τ =>
          (extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t)).symm (extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t) (f_rb τ)) := by
        filter_upwards [ht_nhds] with τ hτ
        refine ((extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t)).left_inv ?_).symm
        let _ : Nonempty (cm1OpenDisk rb) := ⟨(f_rb t).proj⟩
        rw [extChartAt_source]
        have hbase : (f_rb τ).proj ∈ (chartAt ℂ (f_rb t).proj).source := by
          rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
          exact mem_univ _
        simpa [FiberBundle.chartedSpace_chartAt, TangentBundle.trivializationAt_source] using hbase
      exact (ContinuousAt.comp (f := fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t) (f_rb τ))
        hsymm_cont hcont_c).congr hev_inv.symm
    refine ⟨hcont_rb.continuousWithinAt, ?_⟩
    have hfd_g : HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (geodesicVectorField (I := 𝓘(ℝ,ℂ)) g (f t) : ℂ × ℂ)) J' t := by
      have h2 := hic_g.2
      change HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ)) _ (range 𝓘(ℝ,ℝ)) t at h2
      rw [modelWithCornersSelf_coe, range_id] at h2
      exact h2.mono (subset_univ J')
    have hfd_rb : HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t) (f_rb τ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (geodesicVectorField (I := 𝓘(ℝ,ℂ)) gtilde (f_rb t) : ℂ × ℂ)) J' t := by
      rw [hvec_eq]
      exact hfd_g.congr_of_eventuallyEq
        (hev_chart.filter_mono nhdsWithin_le_nhds) hev_chart.self_of_nhds
    change HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_rb t) (f_rb τ)) _
      (J' ∩ range 𝓘(ℝ,ℝ)) t
    rw [modelWithCornersSelf_coe, range_id, inter_univ]
    exact hfd_rb
  have hgeo_rb : IsGeodesicOnWithInitial (I := 𝓘(ℝ,ℂ)) gtilde (fun t => (f_rb t).proj) J' p_rb v :=
    ⟨f_rb, fun _ => rfl, hf_rb0, hf_rb_ic⟩
  have huniq := maximalGeodesic_eqOn (I := 𝓘(ℝ,ℂ)) gtilde hJ'_open hJ'_conn h0J' hgeo_rb
  intro t ht
  have htJ' : t ∈ J' := hIcc_J' ht
  have htJ : t ∈ J := hIcc_J ht
  have hγt : γ t = Exponential.expMap g p (t • (v : TangentSpace 𝓘(ℝ,ℂ) p)) := hγ_eq htJ
  rw [← hγt, ← hf_proj t, ← (hf_rb_val t htJ').1]
  have heq := huniq htJ'
  rw [← Exponential.expMap_smul gtilde p_rb v t] at heq
  exact congrArg Subtype.val heq.symm

/-! ### 2. 1D second-derivative test at an interior local maximum -/

theorem cm1_second_deriv_nonpos_of_isLocalMax {u : ℝ → ℝ} {s₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u s₀) (hmax : IsLocalMax u s₀) :
    deriv u s₀ = 0 ∧ deriv (deriv u) s₀ ≤ 0 := by
  have hd0 : deriv u s₀ = 0 := hmax.deriv_eq_zero
  refine ⟨hd0, ?_⟩
  by_contra hgt
  push Not at hgt
  have hu' : ContDiffAt ℝ 1 (deriv u) s₀ := by
    have h1 := (hu.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact h1
  have hd2 : HasDerivAt (deriv u) (deriv (deriv u) s₀) s₀ :=
    (hu'.differentiableAt one_ne_zero).hasDerivAt
  have hpos_slope : ∀ᶠ s in 𝓝[>] s₀, 0 < deriv u s := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
      (nhdsWithin_mono s₀ (fun _ hx => ne_of_gt hx))
    have hev : ∀ᶠ s in 𝓝[>] s₀, 0 < slope (deriv u) s₀ s :=
      hlim.eventually (Ioi_mem_nhds hgt)
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hgt_s
    have hsub : 0 < s - s₀ := sub_pos.mpr hgt_s
    rw [slope_def_field, hd0, sub_zero, div_pos_iff_of_pos_right hsub] at hs
    exact hs
  have hdiff_ev : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ u s :=
    ((hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by decide)).mono fun s hs =>
      hs.differentiableAt one_ne_zero
  have hcomb : {s | 0 < deriv u s ∧ DifferentiableAt ℝ u s ∧ u s ≤ u s₀} ∈ 𝓝[>] s₀ :=
    hpos_slope.and ((hdiff_ev.and hmax).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
  have hdiff_on : ∀ s ∈ Icc s₀ (s₀ + δ / 2), DifferentiableAt ℝ u s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact hu.differentiableAt (by norm_num)
    · exact (hδ ⟨by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]; linarith [hs.2], hlt⟩).2.1
  have hlt_end : u s₀ < u (s₀ + δ / 2) := by
    have hmono : StrictMonoOn u (Icc s₀ (s₀ + δ / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc s₀ (s₀ + δ / 2))
      · exact fun s hs => (hdiff_on s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hδ ⟨by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2], hs.1⟩).1
    exact hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hle_end : u (s₀ + δ / 2) ≤ u s₀ := by
    have hmem1 : s₀ + δ / 2 ∈ ball s₀ δ := by
      rw [mem_ball, Real.dist_eq, show (s₀ + δ / 2) - s₀ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
      linarith
    exact (hδ ⟨hmem1, show s₀ < s₀ + δ / 2 by linarith⟩).2.2
  linarith

/-! ### 3. Jordan-curve helpers for outward non-return -/

/-- If a Jordan curve `C` lies in `param_disk_minp_inside C_big ∪ C_big`, then
`param_disk_minp_outside C_big ⊆ param_disk_minp_outside C`. -/
theorem cm1_outside_subset_of_curve_subset_closure
    {C_big C : Set ℂ} (hC_big : param_disk_minp_jordan C_big) (hC : param_disk_minp_jordan C)
    (hsub : C ⊆ param_disk_minp_inside C_big ∪ C_big) :
    param_disk_minp_outside C_big ⊆ param_disk_minp_outside C := by
  have sepBig := Schoenflies.jordan_curve_theorem hC_big
  have sepC := Schoenflies.jordan_curve_theorem hC
  let outBig := Schoenflies.outside (param_disk_minp_plane '' C_big)
  let insC := Schoenflies.inside (param_disk_minp_plane '' C)
  let outC := Schoenflies.outside (param_disk_minp_plane '' C)
  have hcover : outBig ⊆ insC ∪ outC := by
    rw [Schoenflies.inside_union_outside]
    intro p hpOut hpC
    obtain ⟨z, hzC, rfl⟩ := hpC
    have hzOut : z ∈ param_disk_minp_outside C_big := param_disk_minp_mem_outside_iff.mpr hpOut
    rcases hsub hzC with hin | hon
    · exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside C_big) hin hzOut
    · exact param_disk_minp_outside_not_mem hzOut hon
  have hout_sub : outBig ⊆ outC := by
    rcases IsPreconnected.subset_or_subset
        (Schoenflies.isOpen_inside (Schoenflies.IsJordanCurve.isClosed hC))
        (Schoenflies.isOpen_outside (Schoenflies.IsJordanCurve.isClosed hC))
        Schoenflies.disjoint_inside_outside hcover
        sepBig.isConnected_outside.isPreconnected with h | h
    · exact absurd (sepC.isBounded_inside.subset h) sepBig.not_isBounded_outside
    · exact h
  intro z hz
  exact param_disk_minp_mem_outside_iff.mpr (hout_sub (param_disk_minp_mem_outside_iff.mp hz))

/-- If `C ⊆ ball (0 : ℂ) ra` with `0 < ra < 1`, then `param_disk_minp_inside C ⊆ ball (0 : ℂ) ra`. -/
theorem cm1_inside_subset_ball_of_curve_subset_ball
    {C : Set ℂ} {ra : ℝ} (hra : 0 < ra) (hra1 : ra < 1) (hC_sub : C ⊆ ball (0 : ℂ) ra) :
    param_disk_minp_inside C ⊆ ball (0 : ℂ) ra := by
  have hC_cl : C ⊆ closedBall (0 : ℂ) 1 :=
    hC_sub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hra1.le))
  intro z hz
  by_contra hnot
  have hge : ra ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
  let R : Set ℂ := (fun t : ℝ => (t : ℂ) * z) '' Ici 1
  have hconn : IsPreconnected R :=
    isPreconnected_Ici.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hdisj : Disjoint R C := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hmem
    have hlt := mem_ball_zero_iff.mp (hC_sub hmem)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [mem_Ici.mp ht])] at hlt
    nlinarith [mem_Ici.mp ht, hra]
  set t_big : ℝ := max (1 / ra) 1
  have ht_ge1 : 1 ≤ t_big := le_max_right _ _
  have hfar_mem : (t_big : ℂ) * z ∈ R := ⟨t_big, ht_ge1, rfl⟩
  have hfar_norm : 1 ≤ ‖(t_big : ℂ) * z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 : 1 / ra ≤ t_big := le_max_left _ _
    have h2 : (1 / ra) * ra = 1 := one_div_mul_cancel hra.ne'
    nlinarith [hra]
  have hfar_out : (t_big : ℂ) * z ∈ param_disk_minp_outside C :=
    param_disk_minp_outside_of_one_le hC_cl (Set.disjoint_left.mp hdisj hfar_mem) hfar_norm
  have hz_out : z ∈ param_disk_minp_outside C :=
    param_disk_minp_subset_outside hconn hdisj hfar_mem hfar_out ⟨(1 : ℝ), mem_Ici.mpr le_rfl, by simp⟩
  exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside C) hz hz_out

/-- Push forward a Fermi ray `{z_max_F + τ : τ > 0}` avoiding `C ⊆ ball 0 ra` into `outside C`. -/
theorem cm1_fermi_ray_in_outside
    {ra rb : ℝ} (hra : 0 < ra) (hrab : ra < rb) (hrb1 : rb < 1)
    {C : Set ℂ} (hC_sub : C ⊆ ball (0 : ℂ) ra)
    (Φ : Diffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk rb) ∞) (z_max_F : ℂ)
    (hmiss : ∀ τ : ℝ, 0 < τ → (Φ (z_max_F + (τ : ℂ))).1 ∉ C) :
    ∀ τ : ℝ, 0 < τ → (Φ (z_max_F + (τ : ℂ))).1 ∈ param_disk_minp_outside C := by
  let ray : ℝ → ℂ := fun τ => (Φ (z_max_F + (τ : ℂ))).1
  have hin_sub_ra : param_disk_minp_inside C ⊆ ball (0 : ℂ) ra :=
    cm1_inside_subset_ball_of_curve_subset_ball hra (hrab.trans hrb1) hC_sub
  have hcl_sub_ra : closure (param_disk_minp_inside C) ⊆ closedBall (0 : ℂ) ra :=
    closure_minimal (hin_sub_ra.trans ball_subset_closedBall) isClosed_closedBall
  have hcl_sub_rb : closure (param_disk_minp_inside C) ⊆ ball (0 : ℂ) rb :=
    hcl_sub_ra.trans (closedBall_subset_ball hrab)
  let K_rb : Set (cm1OpenDisk rb) := Subtype.val ⁻¹' closure (param_disk_minp_inside C)
  have hK_rb_comp : IsCompact K_rb := by
    have hcl_comp : IsCompact (closure (param_disk_minp_inside C)) :=
      (isCompact_closedBall (0 : ℂ) ra).of_isClosed_subset isClosed_closure hcl_sub_ra
    exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe_subtype]; exact hcl_sub_rb)).mpr hcl_comp
  have hpre_comp : IsCompact (Φ.symm '' K_rb) := hK_rb_comp.image Φ.symm.continuous
  obtain ⟨M_K, hMK⟩ := hpre_comp.isBounded.subset_ball (0 : ℂ)
  set τ_far : ℝ := max M_K 0 + ‖z_max_F‖ + 1
  have hτfar_pos : 0 < τ_far := by dsimp [τ_far]; linarith [le_max_right M_K 0, norm_nonneg z_max_F]
  have hfar_not_in : ray τ_far ∉ param_disk_minp_inside C := by
    intro hin
    have hmem_Krb : Φ (z_max_F + (τ_far : ℂ)) ∈ K_rb := subset_closure hin
    have hmem_pre : z_max_F + (τ_far : ℂ) ∈ Φ.symm '' K_rb :=
      ⟨Φ (z_max_F + (τ_far : ℂ)), hmem_Krb, Diffeomorph.symm_apply_apply Φ _⟩
    have hnorm := mem_ball_zero_iff.mp (hMK hmem_pre)
    have htri : τ_far - ‖z_max_F‖ ≤ ‖z_max_F + (τ_far : ℂ)‖ := by
      have h1 := norm_sub_norm_le ((τ_far : ℂ)) (-z_max_F)
      rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hτfar_pos] at h1
      exact h1
    dsimp [τ_far] at htri
    linarith [le_max_left M_K 0]
  have hfar_out : ray τ_far ∈ param_disk_minp_outside C :=
    (param_disk_minp_inside_or_outside (hmiss τ_far hτfar_pos)).resolve_left hfar_not_in
  have hconn_ray : IsPreconnected (ray '' Ioi 0) :=
    isPreconnected_Ioi.image ray
      (continuous_subtype_val.comp (Φ.continuous.comp
        (continuous_const.add Complex.continuous_ofReal))).continuousOn
  have hdisj_ray : Disjoint (ray '' Ioi 0) C := by
    rw [Set.disjoint_left]; rintro _ ⟨τ, hτ, rfl⟩; exact hmiss τ hτ
  intro τ hτ
  exact param_disk_minp_subset_outside hconn_ray hdisj_ray ⟨τ_far, hτfar_pos, rfl⟩ hfar_out
    ⟨τ, hτ, rfl⟩

/-- Case 1 (`(ν s_max).snd = +∂_u Φ(z_max_F)`) contradiction via `param_disk_minp_local_sides`:
both local sides of `γ` at `s_max` meet `param_disk_minp_outside C`. -/
theorem cm1_outward_plus_sign_absurd
    {ra rb : ℝ} (_hrab : ra < rb) (hrb1 : rb < 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk 1)} (curve : AlmostFlatNormalCurve g ν)
    {a b : ℝ} (hγ_inj : InjOn (fun s => ((ν s).proj : ℂ)) (Icc a b))
    {C_big C : Set ℂ} (hC_jordan : param_disk_minp_jordan C)
    (hγ_sub_Cbig : (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆ C_big)
    (hout_sub : param_disk_minp_outside C_big ⊆ param_disk_minp_outside C)
    {s₀ s₁ t₁ s_lo s_hi s_max : ℝ} (hs₀ : s₀ ∈ Ioo a b) (hs₁ : s₁ ∈ Ioo a b)
    (hs₀_ne_s₁ : s₀ ≠ s₁) (hs_lo_eq : s_lo = min s₀ s₁) (hs_hi_eq : s_hi = max s₀ s₁)
    (hs_sub : Icc s_lo s_hi ⊆ Ioo a b) (hs_max_Ioo : s_max ∈ Ioo s_lo s_hi)
    (hs_max_ab : s_max ∈ Ioo a b) (ht₁ : 0 < t₁)
    (hσ_cont : ContinuousOn (fun t : ℝ => (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1) (Icc 0 t₁))
    (hσ_inW : ∀ t ∈ Ioo 0 t₁,
      (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1 ∈ param_disk_minp_inside C_big)
    (hσ_end : Exponential.expMap g (ν s₀).proj (t₁ • (ν s₀).snd) = (ν s₁).proj)
    (hC_eq : C = ((fun s => ((ν s).proj : ℂ)) '' Icc s_lo s_hi) ∪
      ((fun t => (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1) '' Icc 0 t₁))
    (hneg_outside : ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (-δ) 0,
      t • (ν s_max).snd ∈ Exponential.expDomain g (ν s_max).proj ∧
      (Exponential.expMap g (ν s_max).proj (t • (ν s_max).snd)).1 ∈ param_disk_minp_outside C_big)
    (Φ : Diffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk rb) ∞) (z_max_F : ℂ)
    (hΦ_zmax_val : (Φ z_max_F).1 = ((ν s_max).proj : ℂ))
    (hray_out : ∀ τ : ℝ, 0 < τ → (Φ (z_max_F + (τ : ℂ))).1 ∈ param_disk_minp_outside C)
    (hplus : ((ν s_max).snd : ℂ) = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z_max_F (1 : ℂ)) :
    False := by
  let γ : ℝ → cm1OpenDisk 1 := fun s => (ν s).proj
  let σ : ℝ → cm1OpenDisk 1 := fun t => Exponential.expMap g (γ s₀) (t • (ν s₀).snd)
  let A_σ : Set ℂ := (fun t => (σ t).1) '' Icc 0 t₁
  let w_u : ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z_max_F (1 : ℂ)
  let ray : ℝ → ℂ := fun τ => (Φ (z_max_F + (τ : ℂ))).1
  have hγ_cont : Continuous (fun s : ℝ => (γ s).1) :=
    continuous_subtype_val.comp ((contMDiff_proj (TangentSpace 𝓘(ℝ,ℂ))).comp curve.smooth).continuous
  let Ψ_γ : ℂ → cm1OpenDisk 1 := almostFlatFermiMap g ν
  have hz_γ : polarParameterCLM (0, s_max) ∈ almostFlatFermiChartDomain g ν := by
    rw [almost_flat_fermi_chart_mem_domain_iff]
    have hz : (0 : ℝ) • (ν s_max).snd = (0 : TangentSpace 𝓘(ℝ,ℂ) (ν s_max).proj) := zero_smul ℝ _
    rw [hz]; exact Exponential.zero_mem_expDomain g (γ s_max)
  have hG_pos : 0 < almostFlatFermiChartLateralSquare g ν (polarParameterCLM (0, s_max)) := by
    rw [almost_flat_fermi_chart_lateral_square_base g curve s_max]; exact zero_lt_one
  have hloc_γ : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Ψ_γ (polarParameterCLM (0, s_max)) :=
    almost_flat_fermi_chart_local_diffeo g curve
      (almost_flat_fermi_chart_regular_open g curve.smooth) inter_subset_left
      (fun _ hz => hz.2) ⟨polarParameterCLM (0, s_max), hz_γ, hG_pos⟩
  obtain ⟨φ_loc, hφ_src, hφ_eq⟩ := hloc_γ
  have hmiss_compact : (γ s_max).1 ∉ ((fun s => (γ s).1) '' (Icc s_lo s_hi \ Ioo s_lo s_hi)) ∪ A_σ := by
    rintro (⟨s, ⟨hsIcc, hsNot⟩, hseq⟩ | ⟨t, ht, hteq⟩)
    · have hs_eq : s = s_max := hγ_inj (Ioo_subset_Icc_self (hs_sub hsIcc))
        (Ioo_subset_Icc_self hs_max_ab) hseq
      exact hsNot (hs_eq ▸ hs_max_Ioo)
    · by_cases ht0 : t = 0
      · subst ht0
        have h0 : (σ 0).1 = (γ s₀).1 := by
          have hz : (0 : ℝ) • (ν s₀).snd = (0 : TangentSpace 𝓘(ℝ,ℂ) (ν s₀).proj) := zero_smul ℝ _
          change (Exponential.expMap g (γ s₀) ((0 : ℝ) • (ν s₀).snd)).1 = (γ s₀).1
          rw [hz, Exponential.expMap_zero]
        have hseq := hγ_inj (Ioo_subset_Icc_self hs₀) (Ioo_subset_Icc_self hs_max_ab) (h0.symm.trans hteq)
        rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
        · exact (ne_of_lt hs_max_Ioo.1) (by rw [hs_lo_eq, min_eq_left h.le, hseq])
        · exact (ne_of_gt hs_max_Ioo.2) (by rw [hs_hi_eq, max_eq_left h.le, hseq])
      · by_cases ht1 : t = t₁
        · subst ht1
          have hseq := hγ_inj (Ioo_subset_Icc_self hs₁) (Ioo_subset_Icc_self hs_max_ab)
            ((congrArg Subtype.val hσ_end).symm.trans hteq)
          rcases lt_or_gt_of_ne hs₀_ne_s₁ with h | h
          · exact (ne_of_gt hs_max_Ioo.2) (by rw [hs_hi_eq, max_eq_right h.le, hseq])
          · exact (ne_of_lt hs_max_Ioo.1) (by rw [hs_lo_eq, min_eq_right h.le, hseq])
        · have hinW : (γ s_max).1 ∈ param_disk_minp_inside C_big := by
            have h := hσ_inW t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
            change (σ t).1 ∈ param_disk_minp_inside C_big at h
            dsimp only at hteq
            rwa [hteq] at h
          have honCbig : (γ s_max).1 ∈ C_big := hγ_sub_Cbig ⟨s_max, Ioo_subset_Icc_self hs_max_ab, rfl⟩
          exact param_disk_minp_inside_not_mem hinW honCbig
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp φ_loc.open_source _ hφ_src
  obtain ⟨δ_neg, hδ_neg_pos, hδ_neg⟩ := hneg_outside
  set ε₂ : ℝ := min (min (ε₁ / 4) (δ_neg / 2)) (min ((s_max - s_lo) / 2) ((s_hi - s_max) / 2))
  have hε₂_pos : 0 < ε₂ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by linarith [hs_max_Ioo.1]) (by linarith [hs_max_Ioo.2]))
  let K_rest : Set ℂ := ((fun s => (γ s).1) '' (Icc s_lo s_hi \ Ioo (s_max - ε₂) (s_max + ε₂))) ∪ A_σ
  have hK_rest_closed : IsClosed K_rest :=
    ((isCompact_Icc.diff isOpen_Ioo).image hγ_cont).isClosed.union
      (isCompact_Icc.image_of_continuousOn hσ_cont).isClosed
  have hnot_rest : (γ s_max).1 ∉ K_rest := by
    rintro (⟨s, ⟨hsIcc, hsNot⟩, hseq⟩ | hσm)
    · have hs_eq : s = s_max := hγ_inj (Ioo_subset_Icc_self (hs_sub hsIcc))
        (Ioo_subset_Icc_self hs_max_ab) hseq
      exact hsNot (hs_eq ▸ ⟨by linarith, by linarith⟩)
    · exact hmiss_compact (Or.inr hσm)
  have hΨ_cont_at : ContinuousAt (fun z => (Ψ_γ z).1) (polarParameterCLM (0, s_max)) :=
    continuous_subtype_val.continuousAt.comp
      (almost_flat_fermi_chart_mdifferentiableAt g curve.smooth hz_γ).continuousAt
  have hΨ_base : (Ψ_γ (polarParameterCLM (0, s_max))).1 = (γ s_max).1 :=
    congrArg Subtype.val (almost_flat_fermi_chart_base g ν s_max)
  have hpre_rest : (fun z => (Ψ_γ z).1) ⁻¹' K_restᶜ ∈ 𝓝 (polarParameterCLM (0, s_max)) :=
    hΨ_cont_at.preimage_mem_nhds (hK_rest_closed.isOpen_compl.mem_nhds (hΨ_base.symm ▸ hnot_rest))
  obtain ⟨ε₃, hε₃_pos, hε₃_ball⟩ := Metric.mem_nhds_iff.mp hpre_rest
  set ε : ℝ := min ε₂ (ε₃ / 3)
  have hε_pos : 0 < ε := lt_min hε₂_pos (by positivity)
  let Box : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (s_max - ε) (s_max + ε)
  let BoxP : Set ℂ := polarParameterCLM '' Box
  have hBoxP_sub_src : BoxP ⊆ φ_loc.source := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    apply hε₁_sub
    rw [mem_ball, dist_eq_norm]
    have hdiff : polarParameterCLM (t, s) - polarParameterCLM (0, s_max) =
        polarParameterCLM (t, s - s_max) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_zero]
    rw [hdiff]
    have h1 : ‖polarParameterCLM (t, s - s_max)‖ ≤ |t| + |s - s_max| := by
      simpa [polarParameterCLM_re, polarParameterCLM_im] using
        Complex.norm_le_abs_re_add_abs_im (polarParameterCLM (t, s - s_max))
    have h2 : |t| < ε := abs_lt.mpr ht
    have h3 : |s - s_max| < ε := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h4 : ε ≤ ε₁ / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hBoxP_sub_rest : ∀ z ∈ BoxP, (Ψ_γ z).1 ∉ K_rest := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    apply hε₃_ball
    rw [mem_ball, dist_eq_norm]
    have hdiff : polarParameterCLM (t, s) - polarParameterCLM (0, s_max) =
        polarParameterCLM (t, s - s_max) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_zero]
    rw [hdiff]
    have h1 : ‖polarParameterCLM (t, s - s_max)‖ ≤ |t| + |s - s_max| := by
      simpa [polarParameterCLM_re, polarParameterCLM_im] using
        Complex.norm_le_abs_re_add_abs_im (polarParameterCLM (t, s - s_max))
    have h2 : |t| < ε := abs_lt.mpr ht
    have h3 : |s - s_max| < ε := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h4 : ε ≤ ε₃ / 3 := min_le_right _ _
    linarith
  let φ_box : ℝ × ℝ → ℂ := fun x => (Ψ_γ (polarParameterCLM x)).1
  have hcross : ∀ x ∈ Box, φ_box x ∈ C ↔ x.1 = 0 := by
    rintro ⟨t, s⟩ hx
    constructor
    · intro hmemC
      rw [hC_eq] at hmemC
      have hnot_r := hBoxP_sub_rest _ ⟨(t, s), hx, rfl⟩
      rcases hmemC with ⟨s', hs'Icc, hs'eq⟩ | hσm
      · have hs'_Ioo : s' ∈ Ioo (s_max - ε₂) (s_max + ε₂) := by
          by_contra hnot; exact hnot_r (Or.inl ⟨s', ⟨hs'Icc, hnot⟩, hs'eq⟩)
        have hs'_src : polarParameterCLM (0, s') ∈ φ_loc.source := by
          apply hε₁_sub
          rw [mem_ball, dist_eq_norm]
          have hdiff : polarParameterCLM (0, s') - polarParameterCLM (0, s_max) =
              polarParameterCLM (0, s' - s_max) := by
            rw [← map_sub, Prod.mk_sub_mk, sub_zero]
          rw [hdiff]
          have h1 : ‖polarParameterCLM (0, s' - s_max)‖ ≤ |0| + |s' - s_max| := by
            simpa [polarParameterCLM_re, polarParameterCLM_im] using
              Complex.norm_le_abs_re_add_abs_im (polarParameterCLM (0, s' - s_max))
          have h3 : |s' - s_max| < ε₂ := abs_lt.mpr ⟨by linarith [hs'_Ioo.1], by linarith [hs'_Ioo.2]⟩
          have h4 : ε₂ ≤ ε₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
          simp only [abs_zero, zero_add] at h1; linarith
        have hpt_eq : φ_loc (polarParameterCLM (t, s)) = φ_loc (polarParameterCLM (0, s')) := by
          rw [← hφ_eq (hBoxP_sub_src ⟨(t, s), hx, rfl⟩), ← hφ_eq hs'_src]
          apply Subtype.ext
          dsimp only [Ψ_γ]
          rw [almost_flat_fermi_chart_base]
          exact hs'eq.symm
        have harg := φ_loc.injOn (hBoxP_sub_src ⟨(t, s), hx, rfl⟩) hs'_src hpt_eq
        have hre := congrArg Complex.re harg
        simpa [polarParameterCLM_re] using hre
      · exact absurd (Or.inr hσm) hnot_r
    · intro ht0
      subst ht0
      rw [hC_eq]
      refine Or.inl ⟨s, ?_, ?_⟩
      · have h1 : ε ≤ (s_max - s_lo) / 2 :=
          (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : ε ≤ (s_hi - s_max) / 2 :=
          (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      · exact (congrArg Subtype.val (almost_flat_fermi_chart_base g ν s)).symm
  have hBox_cont : ContinuousOn φ_box Box := by
    intro x hx
    have hsrc : polarParameterCLM x ∈ φ_loc.source := hBoxP_sub_src ⟨x, hx, rfl⟩
    have h1 : ContinuousAt (fun z => (φ_loc z).1) (polarParameterCLM x) :=
      continuous_subtype_val.continuousAt.comp
        (φ_loc.contMDiffOn_toFun.continuousOn.continuousAt (φ_loc.open_source.mem_nhds hsrc))
    have hev : (fun z => (Ψ_γ z).1) =ᶠ[𝓝 (polarParameterCLM x)] fun z => (φ_loc z).1 := by
      filter_upwards [φ_loc.open_source.mem_nhds hsrc] with z hz
      rw [hφ_eq hz]
    exact ((h1.congr hev.symm).comp polarParameterCLM.continuous.continuousAt).continuousWithinAt
  have hU_nhds : φ_box '' Box ∈ 𝓝 (γ s_max).1 := by
    have hBox_open : IsOpen BoxP := by
      have h1 : IsOpen Box := isOpen_Ioo.prod isOpen_Ioo
      have hfun : (polarParameterCLM : ℝ × ℝ → ℂ) = Complex.equivRealProdCLM.symm := by
        ext ⟨t, s⟩; apply Complex.ext <;> simp [polarParameterCLM_apply]
      change IsOpen (polarParameterCLM '' Box)
      rw [hfun]
      exact Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap _ h1
    have himg_eq : φ_box '' Box = Subtype.val '' (φ_loc '' BoxP) := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨φ_loc (polarParameterCLM x), ⟨polarParameterCLM x, ⟨x, hx, rfl⟩, rfl⟩,
          congrArg Subtype.val (hφ_eq (hBoxP_sub_src ⟨x, hx, rfl⟩)).symm⟩
      · rintro ⟨q, ⟨z, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, congrArg Subtype.val (hφ_eq (hBoxP_sub_src ⟨x, hx, rfl⟩))⟩
    rw [himg_eq]
    have hopen_img : IsOpen (φ_loc '' BoxP) :=
      φ_loc.toOpenPartialHomeomorph.isOpen_image_of_subset_source hBox_open hBoxP_sub_src
    have hopen_ℂ : IsOpen (Subtype.val '' (φ_loc '' BoxP)) :=
      isOpen_ball.isOpenMap_subtype_val _ hopen_img
    refine hopen_ℂ.mem_nhds ?_
    refine ⟨γ s_max, ⟨polarParameterCLM (0, s_max), ⟨(0, s_max),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩, ?_⟩, rfl⟩
    rw [← hφ_eq hφ_src]; exact almost_flat_fermi_chart_base g ν s_max
  have hsides := param_disk_minp_strip_sides (C := C) (φ := φ_box) (ρ := (0 : ℝ)) (θ := s_max)
    (ε := ε) hε_pos (by simpa only [zero_sub, zero_add] using hBox_cont)
    (by simpa only [zero_sub, zero_add] using hcross)
  have ha_mem : φ_box (-(ε / 2), s_max) ∈ φ_box '' (Ioo ((0 : ℝ) - ε) (0 : ℝ) ×ˢ Ioo (s_max - ε) (s_max + ε)) :=
    ⟨(-(ε / 2), s_max), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have ha_out : φ_box (-(ε / 2), s_max) ∈ param_disk_minp_outside C := by
    apply hout_sub
    have hlt : -(ε / 2) ∈ Ioo (-δ_neg) (0 : ℝ) := by
      have hle : ε ≤ δ_neg / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    have h := (hδ_neg (-(ε / 2)) hlt).2
    simpa only [φ_box, Ψ_γ, almost_flat_fermi_chart_map_apply] using h
  let ray_1 : ℝ → cm1OpenDisk 1 := fun τ =>
    ⟨(Φ (z_max_F + (τ : ℂ))).1, ball_subset_ball hrb1.le (Φ (z_max_F + (τ : ℂ))).2⟩
  have hray_1_0 : ray_1 0 = γ s_max := by
    apply Subtype.ext
    change (Φ (z_max_F + (0 : ℂ))).1 = (γ s_max).1
    rw [add_zero]; exact hΦ_zmax_val
  have hray_1_sm : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ ray_1 0 := by
    let ψ1 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (cm1OpenDisk 1) ℂ ∞ :=
      DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (cm1OpenDisk 1) ⟨γ s_max⟩
    let Φ1 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk 1) ∞ := ψ1.symm
    have hsrc1 : Φ1.source = ball (0 : ℂ) 1 :=
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (cm1OpenDisk 1) ⟨γ s_max⟩
    have hval1 : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1), Φ1 w = ⟨w, hw⟩ := fun w hw => by
      have hw' : w ∈ ψ1.target := by change w ∈ Φ1.source; rw [hsrc1]; exact hw
      exact Subtype.ext (ψ1.right_inv hw')
    have hfun : ray_1 = fun τ : ℝ => Φ1 (Φ (z_max_F + (τ : ℂ))).1 := by
      funext τ; exact (hval1 _ (ball_subset_ball hrb1.le (Φ (z_max_F + (τ : ℂ))).2)).symm
    rw [hfun]
    have hlin_sm : ContDiffAt ℝ ∞ (fun τ : ℝ => z_max_F + (τ : ℂ)) 0 :=
      (contDiffAt_const (c := z_max_F)).add Complex.ofRealCLM.contDiff.contDiffAt
    have hΦ_val : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ => (Φ z).1) (z_max_F + (0 : ℂ)) :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.comp (z_max_F + (0 : ℂ)) Φ.contMDiff.contMDiffAt
    have h_in : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ ((fun z : ℂ => (Φ z).1) ∘ fun τ : ℝ => z_max_F + (τ : ℂ)) 0 :=
      hΦ_val.comp (0 : ℝ) hlin_sm.contMDiffAt
    have h_out : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ1 (Φ (z_max_F + (0 : ℂ))).1 :=
      Φ1.contMDiffOn_toFun.contMDiffAt (Φ1.open_source.mem_nhds
        (by rw [hsrc1]; exact ball_subset_ball hrb1.le (Φ (z_max_F + (0 : ℂ))).2))
    exact h_out.comp (0 : ℝ) h_in
  let pull : ℝ → ℂ := fun τ => φ_loc.symm (ray_1 τ)
  have hpull_0 : pull 0 = polarParameterCLM (0, s_max) := by
    dsimp only [pull]; rw [hray_1_0]
    dsimp only [γ]
    have hbase : almostFlatFermiMap g ν (polarParameterCLM (0, s_max)) = (ν s_max).proj :=
      almost_flat_fermi_chart_base g ν s_max
    have heq_loc : φ_loc (polarParameterCLM (0, s_max)) = (ν s_max).proj :=
      (hφ_eq hφ_src).symm.trans hbase
    rw [← heq_loc]
    exact φ_loc.left_inv hφ_src
  have hφ_target_mem : γ s_max ∈ φ_loc.target := by
    dsimp only [γ]
    have hbase : almostFlatFermiMap g ν (polarParameterCLM (0, s_max)) = (ν s_max).proj :=
      almost_flat_fermi_chart_base g ν s_max
    have heq_loc : φ_loc (polarParameterCLM (0, s_max)) = (ν s_max).proj :=
      (hφ_eq hφ_src).symm.trans hbase
    rw [← heq_loc]
    exact φ_loc.map_source hφ_src
  have hpull_sm : ContDiffAt ℝ ∞ pull 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ φ_loc.symm (ray_1 0) :=
      φ_loc.contMDiffOn_invFun.contMDiffAt (φ_loc.open_target.mem_nhds (hray_1_0.symm ▸ hφ_target_mem))
    exact (h1.comp (0 : ℝ) hray_1_sm).contDiffAt
  have hray_vel0 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ray_1 0 (1 : ℝ) = w_u := by
    have hlin_sm : ContDiffAt ℝ ∞ (fun τ : ℝ => z_max_F + (τ : ℂ)) 0 :=
      (contDiffAt_const (c := z_max_F)).add Complex.ofRealCLM.contDiff.contDiffAt
    have h1 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) (0 : ℝ)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (ray_1 0))
      (hray_1_sm.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) (0 : ℝ)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (Φ (z_max_F + (0 : ℂ))))
      ((Φ.contMDiff.contMDiffAt.comp (0 : ℝ) hlin_sm.contMDiffAt).mdifferentiableAt (by simp))
    have h3 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) (0 : ℝ)
      (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (hlin_sm.differentiableAt (by simp)).mdifferentiableAt
    have hv1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h1
    have hv2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h2
    have hv3 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h3
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => (Φ (z_max_F + (τ : ℂ))).1) 0 1 =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk 1 → ℂ) (ray_1 0)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ray_1 0 1) at hv1
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => (Φ (z_max_F + (τ : ℂ))).1) 0 1 =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) (Φ (z_max_F + (0 : ℂ)))
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => Φ (z_max_F + (τ : ℂ))) 0 1) at hv2
    rw [mfderiv_subtype_val_apply (cm1OpenDisk 1) (ray_1 0)] at hv1
    rw [mfderiv_subtype_val_apply (cm1OpenDisk rb) (Φ (z_max_F + (0 : ℂ)))] at hv2
    have hline1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => z_max_F + (τ : ℂ)) 0 1 = (1 : ℂ) := by
      rw [mfderiv_eq_fderiv]
      have hd : HasDerivAt (fun τ : ℝ => z_max_F + (τ : ℂ)) (1 : ℂ) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z_max_F
      change fderiv ℝ (fun τ : ℝ => z_max_F + (τ : ℂ)) 0 1 = 1
      rw [hd.hasFDerivAt.fderiv]; simp
    have h3' : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => Φ (z_max_F + (τ : ℂ))) 0 1 = w_u := by
      change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => Φ (z_max_F + (τ : ℂ))) 0 1 =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (z_max_F + (0 : ℂ))
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ : ℝ => z_max_F + (τ : ℂ)) 0 1) at hv3
      rw [hline1, add_zero] at hv3
      exact hv3
    exact hv1.symm.trans (hv2.trans h3')
  have hdpull0 : deriv pull 0 = (1 : ℂ) := by
    have hev_comp : (fun τ => φ_loc (pull τ)) =ᶠ[𝓝 (0 : ℝ)] ray_1 := by
      filter_upwards [hray_1_sm.continuousAt.preimage_mem_nhds
        (φ_loc.open_target.mem_nhds (hray_1_0.symm ▸ hφ_target_mem))] with τ hτ
      exact φ_loc.right_inv hτ
    have hch := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) (0 : ℝ)
      ((φ_loc.contMDiffOn_toFun.contMDiffAt (φ_loc.open_source.mem_nhds
        (hpull_0.symm ▸ hφ_src))).mdifferentiableAt (by simp))
      (hpull_sm.differentiableAt (by simp)).mdifferentiableAt
    have hv := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hch
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => φ_loc (pull τ)) 0 1 =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ_loc (pull 0) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) pull 0 1) at hv
    have h_lhs : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun τ => φ_loc (pull τ)) 0 1 = w_u := by
      have h1 := DFunLike.congr_fun (hev_comp.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))) (1 : ℝ)
      exact h1.trans hray_vel0
    have h_φ1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ_loc (polarParameterCLM (0, s_max)) (1 : ℂ) = w_u := by
      have hev_φ : (φ_loc : ℂ → cm1OpenDisk 1) =ᶠ[𝓝 (polarParameterCLM (0, s_max))] Ψ_γ := by
        filter_upwards [φ_loc.open_source.mem_nhds hφ_src] with z hz
        exact (hφ_eq hz).symm
      have h1 := DFunLike.congr_fun (hev_φ.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))) (1 : ℂ)
      exact h1.trans ((almost_flat_fermi_chart_radial_base g curve.smooth s_max).trans hplus)
    have hmf_p : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) pull 0 1 = deriv pull 0 := by rw [mfderiv_eq_fderiv]; rfl
    rw [hmf_p, h_lhs] at hv
    have hhv : w_u = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ_loc (polarParameterCLM (0, s_max)) (deriv pull 0) := by
      rw [← hpull_0]; exact hv
    have hφ_inj : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ_loc (polarParameterCLM (0, s_max))) := by
      have hloc_at : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ φ_loc (polarParameterCLM (0, s_max)) :=
        ⟨φ_loc, hφ_src, fun _ _ => rfl⟩
      exact (hloc_at.mfderivToContinuousLinearEquiv (by simp)).injective
    exact hφ_inj (hhv.symm.trans h_φ1.symm)
  have hre_deriv : HasDerivAt (fun τ => (pull τ).re) 1 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hpull_sm.differentiableAt (by simp)).hasDerivAt
    rw [hdpull0] at h
    exact h
  have hev_re_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (pull τ).re := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hre_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx))
    filter_upwards [hlim.eventually (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with τ hτ hpos
    rw [slope_def_field, hpull_0, polarParameterCLM_re, sub_zero, sub_zero,
      div_pos_iff_of_pos_right hpos] at hτ
    exact hτ
  have hev_in_box : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (pull τ).re < ε ∧ (pull τ).im ∈ Ioo (s_max - ε) (s_max + ε) ∧ ray_1 τ ∈ φ_loc.target := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), (pull τ).re < ε :=
      (Complex.continuous_re.continuousAt.comp hpull_sm.continuousAt).eventually
        (Iio_mem_nhds (show (pull 0).re < ε by rw [hpull_0, polarParameterCLM_re]; exact hε_pos))
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), (pull τ).im ∈ Ioo (s_max - ε) (s_max + ε) :=
      (Complex.continuous_im.continuousAt.comp hpull_sm.continuousAt).eventually
        (isOpen_Ioo.mem_nhds (show (pull 0).im ∈ Ioo (s_max - ε) (s_max + ε) by
          rw [hpull_0, polarParameterCLM_im]; exact ⟨by linarith, by linarith⟩))
    have h3 : ∀ᶠ τ in 𝓝 (0 : ℝ), ray_1 τ ∈ φ_loc.target :=
      hray_1_sm.continuousAt.eventually
        (φ_loc.open_target.mem_nhds (hray_1_0.symm ▸ hφ_target_mem))
    exact (h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds
  have hev_all : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      0 < τ ∧ 0 < (pull τ).re ∧ (pull τ).re < ε ∧ (pull τ).im ∈ Ioo (s_max - ε) (s_max + ε) ∧
        ray_1 τ ∈ φ_loc.target := by
    filter_upwards [self_mem_nhdsWithin, hev_re_pos, hev_in_box] with τ hτ hpos hbox
    exact ⟨hτ, hpos, hbox.1, hbox.2.1, hbox.2.2⟩
  obtain ⟨τ₀, hτ₀_pos, hre_pos, hre_lt, him_mem, htar⟩ := hev_all.exists
  have hb_mem : ray τ₀ ∈ φ_box '' (Ioo (0 : ℝ) ((0 : ℝ) + ε) ×ˢ Ioo (s_max - ε) (s_max + ε)) := by
    refine ⟨((pull τ₀).re, (pull τ₀).im),
      ⟨⟨hre_pos, by linarith⟩, him_mem⟩, ?_⟩
    change (Ψ_γ (polarParameterCLM ((pull τ₀).re, (pull τ₀).im))).1 = (Φ (z_max_F + (τ₀ : ℂ))).1
    rw [almost_flat_fermi_chart_parameter_eq (pull τ₀)]
    have hsrc_p : pull τ₀ ∈ φ_loc.source := φ_loc.map_target htar
    rw [hφ_eq hsrc_p]
    exact congrArg Subtype.val (φ_loc.right_inv htar)
  have hb_out : ray τ₀ ∈ param_disk_minp_outside C := hray_out τ₀ hτ₀_pos
  have hcontra := param_disk_minp_local_sides hC_jordan (by simpa only [φ_box, Ψ_γ,
      almost_flat_fermi_chart_base] using hsides.1)
    (by simpa only [zero_sub, zero_add] using hU_nhds)
    (by simpa only [zero_sub, zero_add] using hsides.2.1)
    hsides.2.2.1 hsides.2.2.2.1 hsides.2.2.2.2.1 hsides.2.2.2.2.2 ha_mem hb_mem
  rcases hcontra with ha_in | hb_in
  · exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside C) ha_in ha_out
  · exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside C) hb_in hb_out


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_expMap_eq_of_agree_on_openDisk
#print axioms TwoAxisHelicoid.cm1_second_deriv_nonpos_of_isLocalMax
#print axioms TwoAxisHelicoid.cm1_outside_subset_of_curve_subset_closure
#print axioms TwoAxisHelicoid.cm1_fermi_ray_in_outside
#print axioms TwoAxisHelicoid.cm1_outward_plus_sign_absurd
