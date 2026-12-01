import TwoAxisHelicoid.CM1FermiOutwardCrosscutBase
import TwoAxisHelicoid.CM1FermiOutwardNonreturn
import TwoAxisHelicoid.CM1F6StripData

/-!
# CM I Corollary II.1.23 on a Crosscut Region of a Regular F6 Barrier Disk (`CM1FermiOutwardCrosscut`)

Bridges `CM1FermiOutwardCrosscutBase`, `CM1FermiOutwardNonreturn`, `CM1FermiOutwardCore`,
`ParamDiskCrosscutCounting`, and `SpacerSwept` to prove:

1. `cm1_expMap_mem_expDomain_of_agree_on_openDisk`: reverse geodesic lift — if `gtilde` on
   `cm1OpenDisk rb` agrees with `g` on `ball (0 : ℂ) ra` and `t ↦ expMap gtilde p_rb (t • v)`
   stays in `ball (0 : ℂ) ra` on `[0, t₁]`, then `t • v ∈ expDomain g p` and the two geodesics
   coincide on `[0, t₁]`.
2. `cm1_unit_speed_geodesic_eVariationOn_le`: Euclidean variation of a unit-speed geodesic on
   `[0, T]` is at most `ENNReal.ofReal T`.
3. `cm1_crosscut_inD_and_stayW`: proves outward ray existence `inD`, containment inside the
   crosscut region `W = Σ(iL, iR)` on `(0, R]`, and variation `≤ t` for all `(t, s₀) ∈ [0, R] × [0, L]`.
4. `cm1_crosscut_strip_boundary_distance`: proves the Euclidean boundary-distance lower bound for
   every point `almostFlatFermiMap g ν z` (`z ∈ almostFlatStrip L R`).
5. `cm1_f6_corII123_on_crosscut_region`: **unconditional CM I Corollary II.1.23 on `barrierRegularLocus Q`**
   along any horizontal circle arc of a crosscut region (no symmetric `(R + r₁/2)`-ball compactness
   assumed!).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric MeasureTheory InnerProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators Interval
  RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Topology
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Reverse geodesic agreement (`gtilde` staying in `ball 0 ra` ⇒ `expDomain g`) -/

private theorem cm1_cc_chartBasisVecFiber {r : ℝ} (a x : cm1OpenDisk r)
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
    tangentCoordChange_opens (I := 𝓘(ℝ,ℂ)) a x x (mem_univ _),
    tangentBundleCore_coordChange_achart]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id]
  rfl

private theorem cm1_cc_christoffel_agree {ra rb : ℝ} (hrab : ra < rb) (hrb1 : rb < 1)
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
      cm1_cc_chartBasisVecFiber, cm1_cc_chartBasisVecFiber,
      cm1_cc_chartBasisVecFiber, cm1_cc_chartBasisVecFiber]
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

/-- **Reverse geodesic agreement**: if `gtilde` on `cm1OpenDisk rb` agrees with `g` on `ball 0 ra`
and `t ↦ expMap gtilde p_rb (t • v)` stays in `ball 0 ra` on `[0, t₁]` (`0 ≤ t₁`), then
`t • v ∈ expDomain g p` and `(expMap g p (t • v)).1 = (expMap gtilde p_rb (t • v)).1` on `[0, t₁]`. -/
theorem cm1_expMap_mem_expDomain_of_agree_on_openDisk {ra rb : ℝ} (hrab : ra < rb) (hrb1 : rb < 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    (gtilde : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (hagree : ∀ (x : cm1OpenDisk rb), (x : ℂ) ∈ ball (0 : ℂ) ra → ∀ v w : ℂ,
      gtilde.inner x v w = g.inner ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w)
    {p_rb : cm1OpenDisk rb} {v : ℂ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hdom : t₁ • (v : TangentSpace 𝓘(ℝ,ℂ) p_rb) ∈ Exponential.expDomain gtilde p_rb)
    (hstay : ∀ t ∈ Icc (0 : ℝ) t₁,
      (Exponential.expMap gtilde p_rb (t • (v : TangentSpace 𝓘(ℝ,ℂ) p_rb))).1 ∈ ball (0 : ℂ) ra) :
    let p : cm1OpenDisk 1 := ⟨p_rb.1, ball_subset_ball hrb1.le p_rb.2⟩
    ∀ t ∈ Icc (0 : ℝ) t₁,
      t • (v : TangentSpace 𝓘(ℝ,ℂ) p) ∈ Exponential.expDomain g p ∧
      (Exponential.expMap g p (t • (v : TangentSpace 𝓘(ℝ,ℂ) p))).1 =
        (Exponential.expMap gtilde p_rb (t • (v : TangentSpace 𝓘(ℝ,ℂ) p_rb))).1 := by
  intro p
  obtain ⟨γ, J, hJ_open, hJ_conn, hsubJ, ⟨f, hf_proj, hf0, hf_ic⟩, hγ_eq⟩ :=
    Exponential.exists_isGeodesicOnWithInitial_eqOn_expMap (g := gtilde) (p := p_rb) (v := v) hdom
  have hIcc_J : Icc (0 : ℝ) t₁ ⊆ J := by rwa [uIcc_of_le ht₁] at hsubJ
  have hf_cont : ContinuousOn (fun t => ((f t).proj : ℂ)) J := by
    intro t ht
    have h1 : ContinuousAt f t := (hf_ic t ht).1.continuousAt (hJ_open.mem_nhds ht)
    have hproj : Continuous (fun q : TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb) => q.proj) :=
      (contMDiff_proj (n := ∞) (IB := 𝓘(ℝ,ℂ)) (B := cm1OpenDisk rb) (TangentSpace 𝓘(ℝ,ℂ))).continuous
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
  let f_1 : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk 1) := fun t =>
    TotalSpace.mk' ℂ ⟨((f t).proj : ℂ), ball_subset_ball hrb1.le (f t).proj.2⟩ (f t).snd
  have hf_1_0 : f_1 0 = TotalSpace.mk' ℂ p v := by
    refine TotalSpace.ext ?_ ?_
    · apply Subtype.ext; change ((f 0).proj : ℂ) = p_rb.1; rw [hf0]
    · have h2 : (f 0).snd = v := by rw [hf0]
      exact heq_of_eq h2
  have hf_1_ic : IsMIntegralCurveOn f_1 (geodesicVectorField (I := 𝓘(ℝ,ℂ)) g) J' := by
    intro t ht
    have ht_nhds : J' ∈ 𝓝 t := hJ'_open.mem_nhds ht
    have ht_J : t ∈ J := (hδ_sub ht).1
    have hft_ra : ((f t).proj : ℂ) ∈ ball (0 : ℂ) ra := (hδ_sub ht).2
    have hic_gt := (hf_ic t ht_J).hasMFDerivAt (hJ_open.mem_nhds ht_J)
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
    have hvec_eq : (geodesicVectorField (I := 𝓘(ℝ,ℂ)) g (f_1 t) : ℂ × ℂ) =
        (geodesicVectorField (I := 𝓘(ℝ,ℂ)) gtilde (f t) : ℂ × ℂ) := by
      rw [geodesicVectorField_def, geodesicVectorField_def]
      have hchr := cm1_cc_christoffel_agree hrab hrb1 g gtilde hagree (f t).proj hft_ra
        (f t).snd (f t).snd
      exact Prod.ext rfl (congrArg Neg.neg hchr.symm)
    have hev_chart : (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t) (f_1 τ)) =ᶠ[𝓝 t]
        fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ) := by
      filter_upwards [ht_nhds] with τ _
      rw [h_tangent_map 1 (f_1 t) (f_1 τ), h_tangent_map rb (f t) (f τ)]
      rfl
    have hcont_1 : ContinuousAt f_1 t := by
      have hcont_gt : ContinuousAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ)) t :=
        (continuousAt_extChartAt (I := 𝓘(ℝ,ℂ).tangent) (f t)).comp
          ((hf_ic t ht_J).1.continuousAt (hJ_open.mem_nhds ht_J))
      have hcont_c : ContinuousAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t) (f_1 τ)) t :=
        hcont_gt.congr hev_chart.symm
      have hsymm_cont : ContinuousAt (extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t)).symm
          (extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t) (f_1 t)) :=
        continuousAt_extChartAt_symm (I := 𝓘(ℝ,ℂ).tangent) (f_1 t)
      have hev_inv : f_1 =ᶠ[𝓝 t] fun τ =>
          (extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t)).symm (extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t) (f_1 τ)) := by
        filter_upwards [ht_nhds] with τ _
        refine ((extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t)).left_inv ?_).symm
        let _ : Nonempty (cm1OpenDisk 1) := ⟨(f_1 t).proj⟩
        rw [extChartAt_source]
        have hbase : (f_1 τ).proj ∈ (chartAt ℂ (f_1 t).proj).source := by
          rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
          exact mem_univ _
        simpa [FiberBundle.chartedSpace_chartAt, TangentBundle.trivializationAt_source] using hbase
      exact (ContinuousAt.comp (f := fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t) (f_1 τ))
        hsymm_cont hcont_c).congr hev_inv.symm
    refine ⟨hcont_1.continuousWithinAt, ?_⟩
    have hfd_gt : HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (geodesicVectorField (I := 𝓘(ℝ,ℂ)) gtilde (f t) : ℂ × ℂ)) J' t := by
      have h2 := hic_gt.2
      change HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f t) (f τ)) _ (range 𝓘(ℝ,ℝ)) t at h2
      rw [modelWithCornersSelf_coe, range_id] at h2
      exact h2.mono (subset_univ J')
    have hfd_1 : HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t) (f_1 τ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (geodesicVectorField (I := 𝓘(ℝ,ℂ)) g (f_1 t) : ℂ × ℂ)) J' t := by
      rw [hvec_eq]
      exact hfd_gt.congr_of_eventuallyEq
        (hev_chart.filter_mono nhdsWithin_le_nhds) hev_chart.self_of_nhds
    change HasFDerivWithinAt (fun τ => extChartAt 𝓘(ℝ,ℂ).tangent (f_1 t) (f_1 τ)) _
      (J' ∩ range 𝓘(ℝ,ℝ)) t
    rw [modelWithCornersSelf_coe, range_id, inter_univ]
    exact hfd_1
  have hgeo_1 : IsGeodesicOnWithInitial (I := 𝓘(ℝ,ℂ)) g (fun t => (f_1 t).proj) J' p v :=
    ⟨f_1, fun _ => rfl, hf_1_0, hf_1_ic⟩
  have huniq := maximalGeodesic_eqOn (I := 𝓘(ℝ,ℂ)) g hJ'_open hJ'_conn h0J' hgeo_1
  intro t ht
  have htJ' : t ∈ J' := hIcc_J' ht
  have htJ : t ∈ J := hIcc_J ht
  refine ⟨Exponential.smul_mem_expDomain_iff.mpr
    ⟨fun τ => (f_1 τ).proj, J', hJ'_open, hJ'_conn, h0J', htJ', hgeo_1⟩, ?_⟩
  have heq := huniq htJ'
  rw [← Exponential.expMap_smul g p v t] at heq
  have hγt : γ t = Exponential.expMap gtilde p_rb (t • (v : TangentSpace 𝓘(ℝ,ℂ) p_rb)) := hγ_eq htJ
  rw [← hγt, ← hf_proj t]
  exact congrArg Subtype.val heq

/-! ## 2. Variation of a unit-speed geodesic is at most elapsed time -/

/-- A unit-speed `gtilde`-geodesic staying in `ball 0 ra` on `[0, T]` (`0 ≤ T`), where `gtilde`
agrees with the isometric immersion metric `g` of `Y`, has Euclidean variation at most `ENNReal.ofReal T`. -/
theorem cm1_unit_speed_geodesic_eVariationOn_le
    {ra rb : ℝ} (hrb1 : rb < 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    (gtilde : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb))
    (hagree : ∀ (x : cm1OpenDisk rb), (x : ℂ) ∈ ball (0 : ℂ) ra → ∀ v w : ℂ,
      gtilde.inner x v w = g.inner ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w)
    (hgt_full : ∀ (x : cm1OpenDisk rb) (v : TangentSpace 𝓘(ℝ,ℂ) x),
      v ∈ Exponential.expDomain gtilde x)
    {Y : cm1OpenDisk 1 → Fin 3 → ℝ}
    (hY_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hY_iso : ∀ (x : cm1OpenDisk 1) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w) =
          g.inner x v w)
    {p₀ : cm1OpenDisk rb} {v₀ : ℂ} (hv₀ : gtilde.inner p₀ v₀ v₀ = 1)
    {T : ℝ} (_hT : 0 ≤ T)
    (hstay : ∀ t ∈ Icc (0 : ℝ) T, (Exponential.expMap gtilde p₀ (t • v₀)).1 ∈ ball (0 : ℂ) ra) :
    eVariationOn (fun t : ℝ => coordinateToEuclidean
      (Y ⟨(Exponential.expMap gtilde p₀ (t • v₀)).1,
        ball_subset_ball hrb1.le (Exponential.expMap gtilde p₀ (t • v₀)).2⟩)) (Icc 0 T) ≤
      ENNReal.ofReal T := by
  let ν_c : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb) := fun _ => TotalSpace.mk' ℂ p₀ v₀
  have hν_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν_c := contMDiff_const
  let σ : ℝ → cm1OpenDisk rb := fun t => Exponential.expMap gtilde p₀ (t • v₀)
  have hσ_sm : ∀ t : ℝ, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ σ t := fun t => by
    have hz : polarParameterCLM (t, 0) ∈ almostFlatFermiChartDomain gtilde ν_c := by
      rw [almost_flat_fermi_chart_mem_domain_iff]; exact hgt_full p₀ _
    exact almost_flat_fermi_chart_ray_smooth gtilde hν_sm hz
  have hσ_speed : ∀ t : ℝ, gtilde.inner (σ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ)) = 1 := fun t => by
    have hz : polarParameterCLM (t, 0) ∈ almostFlatFermiChartDomain gtilde ν_c := by
      rw [almost_flat_fermi_chart_mem_domain_iff]; exact hgt_full p₀ _
    exact almost_flat_fermi_chart_ray_speed gtilde hν_sm (fun _ => hv₀) hz
  let ι : cm1OpenDisk rb → cm1OpenDisk 1 := fun x => ⟨x.1, ball_subset_ball hrb1.le x.2⟩
  have hι_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ ι := by
    let ψ1 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (cm1OpenDisk 1) ℂ ∞ :=
      DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (cm1OpenDisk 1) ⟨ι p₀⟩
    let Φ1 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk 1) ∞ := ψ1.symm
    have hsrc1 : Φ1.source = ball (0 : ℂ) 1 :=
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (cm1OpenDisk 1) ⟨ι p₀⟩
    have hval1 : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1), Φ1 w = ⟨w, hw⟩ := fun w hw => by
      have hw' : w ∈ ψ1.target := by change w ∈ Φ1.source; rw [hsrc1]; exact hw
      exact Subtype.ext (ψ1.right_inv hw')
    intro x
    have hfun : ι = fun y => Φ1 y.1 := funext fun y => (hval1 y.1 (ball_subset_ball hrb1.le y.2)).symm
    rw [hfun]
    exact (Φ1.contMDiffOn_toFun.contMDiffAt (Φ1.open_source.mem_nhds
      (by rw [hsrc1]; exact ball_subset_ball hrb1.le x.2))).comp x (contMDiff_subtype_val (n := ∞)).contMDiffAt
  have hι_mf : ∀ (x : cm1OpenDisk rb) (u : ℂ), mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ι x u = u := by
    intro x u
    have h1 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) x
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (ι x))
      ((hι_sm x).mdifferentiableAt (by simp))
    have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h1
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk rb → ℂ) x u =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk 1 → ℂ) (ι x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ι x u) at hv
    rw [mfderiv_subtype_val_apply (cm1OpenDisk rb) x u, mfderiv_subtype_val_apply (cm1OpenDisk 1) _ _] at hv
    exact hv.symm
  let c : ℝ → SurfaceEuclideanSpace := fun t => coordinateToEuclidean (Y (ι (σ t)))
  have hc_diff : ∀ t : ℝ, DifferentiableAt ℝ c t := fun t =>
    (((coordinateToEuclidean.contDiff.contMDiff.comp hY_sm).comp hι_sm).contMDiffAt.comp t
      (hσ_sm t)).mdifferentiableAt (by simp) |>.differentiableAt
  have hc_deriv_norm : ∀ t ∈ Icc (0 : ℝ) T, ‖deriv c t‖ ≤ 1 := by
    intro t ht
    have hcomp1 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,SurfaceEuclideanSpace)) t
      (((coordinateToEuclidean.contDiff.contMDiff.comp hY_sm).comp hι_sm).mdifferentiable (by simp) (σ t))
      ((hσ_sm t).mdifferentiableAt (by simp))
    have hcomp2 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,SurfaceEuclideanSpace)) (σ t)
      ((coordinateToEuclidean.contDiff.contMDiff.comp hY_sm).mdifferentiable (by simp) (ι (σ t)))
      ((hι_sm (σ t)).mdifferentiableAt (by simp))
    have hd : deriv c t =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ι (σ t))
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ)) := by
      have h1 : deriv c t = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace)
          (((coordinateToEuclidean ∘ Y) ∘ ι) ∘ σ) t (1 : ℝ) := by
        rw [mfderiv_eq_fderiv]; rfl
      have h2 := congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L (1 : ℝ)) hcomp1
      have h3 := congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ))) hcomp2
      have h2' : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace)
          (((coordinateToEuclidean ∘ Y) ∘ ι) ∘ σ) t (1 : ℝ) =
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ((coordinateToEuclidean ∘ Y) ∘ ι) (σ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ)) := h2
      have h3' : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ((coordinateToEuclidean ∘ Y) ∘ ι) (σ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ)) =
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ι (σ t))
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ι (σ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ))) := h3
      exact h1.trans (h2'.trans (h3'.trans (congrArg
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ι (σ t)))
        (hι_mf (σ t) _))))
    have hsq : ‖deriv c t‖ ^ 2 = 1 := by
      let v_t : ℂ := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) σ t (1 : ℝ)
      rw [← real_inner_self_eq_norm_sq, hd]
      change inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ι (σ t)) v_t)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ι (σ t)) v_t) = 1
      rw [hY_iso (ι (σ t)) v_t v_t, ← hagree (σ t) (hstay t ht) v_t v_t]
      exact hσ_speed t
    exact le_of_sq_le_sq (by rw [hsq]; norm_num) zero_le_one
  have hlip : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, dist (c a) (c b) ≤ |a - b| := by
    intro a ha b hb
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hc_diff t) hc_deriv_norm hb ha
    simpa only [one_mul] using h
  rw [eVariationOn]
  refine iSup_le fun p => ?_
  rcases p with ⟨n, u, hmono, hmem⟩
  have hsum : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.range k, edist (c (u (i + 1))) (c (u i)) ≤
        ENNReal.ofReal (u k - u 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : m ≤ n := Nat.le_of_succ_le hk
      have h1 : edist (c (u (m + 1))) (c (u m)) ≤ ENNReal.ofReal (u (m + 1) - u m) := by
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : u m ≤ u (m + 1) := hmono (Nat.le_succ m)
        have hdist := hlip _ (hmem (m + 1)) _ (hmem m)
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      have h0m : u 0 ≤ u m := hmono (Nat.zero_le m)
      have hmm1 : u m ≤ u (m + 1) := hmono (Nat.le_succ m)
      calc ∑ i ∈ Finset.range m, edist (c (u (i + 1))) (c (u i)) +
            edist (c (u (m + 1))) (c (u m))
          ≤ ENNReal.ofReal (u m - u 0) + ENNReal.ofReal (u (m + 1) - u m) := add_le_add (ih hm) h1
        _ = ENNReal.ofReal (u (m + 1) - u 0) := by
            rw [← ENNReal.ofReal_add (sub_nonneg.mpr h0m) (sub_nonneg.mpr hmm1)]
            congr 1; ring
  have hfin := hsum n le_rfl
  refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [(hmem n).2, (hmem 0).1]

/-! ## 3. Outward ray existence (`inD`), region containment (`stayW`), and variation bound -/

/-- **Outward-ray `inD` + `stayW` + variation bound on a crosscut region**:
on a conformal `K ≤ 0` minimal disk `(cm1OpenDisk 1, g, Y)` extending continuously to `F` on
`closedBall 0 1` with crosscut setting `H`, every outward normal geodesic `σ_{s₀}(t)` (`s₀ ∈ [0, L]`,
`t ∈ [0, R]`) exists in `expDomain g (ν s₀).proj`, stays strictly inside `W = Σ(iL, iR)` on `(0, R]`,
and has Euclidean variation at most `ENNReal.ofReal t`. -/
theorem cm1_crosscut_inD_and_stayW
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    {lam : ℂ → ℝ} (hlam_sm : ContDiffOn ℝ ∞ lam (ball (0 : ℂ) 1))
    (hlam_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < lam z)
    (hconf : ∀ (x : cm1OpenDisk 1) (v w : ℂ), g.inner x v w = (lam x.1) ^ 2 * inner ℝ v w)
    (hnonpos : ∀ (x : cm1OpenDisk 1) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {Y : cm1OpenDisk 1 → Fin 3 → ℝ}
    (hY_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hY_iso : ∀ (x : cm1OpenDisk 1) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w) =
          g.inner x v w)
    {F : ℂ → Fin 3 → ℝ} (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hFY : ∀ x : cm1OpenDisk 1, F x.1 = Y x)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} {θη : ℝ} {K Near : Set ℂ}
    {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α : ℤ → ℤ → Set ℂ}
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α)
    (nearSub : Near ⊆ sphere (0 : ℂ) 1)
    (nearLow : ∀ w ∈ Near, F w 0 ≤ 3 * ρ / 4)
    {Rf : ℝ} (farBound : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖coordinateToEuclidean (F w)‖)
    {iL iR kM kP : ℤ} {M : ℕ} (hM : 2 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ iR) (high : iR ≤ (m₀ : ℤ) - 1)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk 1)} (curve : AlmostFlatNormalCurve g ν)
    {a b L R : ℝ} (hab : a < b) (ha0 : a < 0) (hLb : L < b) (_hL0 : 0 ≤ L) (hR0 : 0 < R)
    (hγ_inj : InjOn (fun s => ((ν s).proj : ℂ)) (Icc a b))
    (hγ_img : (fun s => ((ν s).proj : ℂ)) '' Ioo a b =
      φ '' ({ρ} ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
    (hγ_sub : (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆
      φ '' ({ρ} ×ˢ Icc (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
    (hγ_mid : ∀ s ∈ Icc 0 L, ∃ θ ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP),
      ((ν s).proj : ℂ) = φ (ρ, θ))
    (hcurv_pos : ∀ s ∈ Ioo a b, 0 < almostFlatGeodesicCurvature Y ν s)
    (hball : ∀ s ∈ Icc 0 L, ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * ρ)
    (hpos_inW : ∀ s ∈ Icc 0 L, ∃ δ > (0 : ℝ), ∀ t ∈ Ioo 0 δ,
      t • (ν s).snd ∈ Exponential.expDomain g (ν s).proj ∧
      (Exponential.expMap g (ν s).proj (t • (ν s).snd)).1 ∈
        param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    (hneg_outside : ∀ s ∈ Ioo a b, ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (-δ) 0,
      t • (ν s).snd ∈ Exponential.expDomain g (ν s).proj ∧
      (Exponential.expMap g (ν s).proj (t • (ν s).snd)).1 ∈
        param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    (hR_M : R < ((M : ℝ) - 2) * ρ)
    (hR_Rf : 2 * ρ + R < Rf) :
    ∀ s₀ ∈ Icc 0 L, ∀ t ∈ Icc 0 R,
      t • (ν s₀).snd ∈ Exponential.expDomain g (ν s₀).proj ∧
      (0 < t → (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1 ∈
        param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR)) ∧
      eVariationOn (fun τ => coordinateToEuclidean
        (F (Exponential.expMap g (ν s₀).proj (τ • (ν s₀).snd)).1)) (Icc 0 t) ≤ ENNReal.ofReal t := by
  classical
  have hLR : iL < iR := by omega
  have hL1 : iL ≤ (m₀ : ℤ) - 1 := by omega
  have hR0' : (0 : ℤ) ≤ iR := by omega
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  let C_big : Set ℂ := param_disk_cross_loop φ ρ σ θ' α iL iR
  let W : Set ℂ := param_disk_minp_inside C_big
  have hC_big : param_disk_minp_jordan C_big := param_disk_cross_loop_jordan H low hLR high
  have hC_sub_cl : C_big ⊆ closedBall (0 : ℂ) 1 := param_disk_cross_loop_subset H low hLR high
  have hW_sub_ball : W ⊆ ball (0 : ℂ) 1 := param_disk_minp_inside_subset_ball hC_sub_cl
  have hclW_sub : closure W ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (hW_sub_ball.trans ball_subset_closedBall) isClosed_closedBall
  have hNear_out : Near ⊆ param_disk_minp_outside C_big :=
    param_disk_cross_region_near H low hLR high nearSub nearLow
  have hγ_sub_Cbig : (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆ C_big := by
    intro w hw
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hγ_sub hw
    have hθL := (H.thetaBounds low hL1).2.1
    have hθR := (H.thetaBounds hR0' high).1
    exact param_disk_cross_mem_loop.mpr (Or.inr (Or.inl
      ⟨x, ⟨hx1, by linarith [hx2.1, Real.pi_pos], by linarith [hx2.2, Real.pi_pos]⟩, rfl⟩))
  -- 1. Build a compact trapping set `K_trap ⊆ ball 0 1` covering `γ([a, b])` and `{w ∈ cl W | ‖F w‖ ≤ 2 ρ + R}`!
  have hγ_cont : Continuous (fun s : ℝ => ((ν s).proj : ℂ)) :=
    continuous_subtype_val.comp ((contMDiff_proj (TangentSpace 𝓘(ℝ,ℂ))).comp curve.smooth).continuous
  let K_W : Set ℂ := {w ∈ closure W | ‖coordinateToEuclidean (F w)‖ ≤ 2 * ρ + R}
  have hKW_closed : IsClosed K_W := by
    have hcontN : ContinuousOn (fun w => ‖coordinateToEuclidean (F w)‖) (closedBall (0 : ℂ) 1) :=
      (continuous_norm.comp coordinateToEuclidean.continuous).comp_continuousOn hF_cont
    have hcl_eq : K_W = closure W ∩ ((closedBall (0 : ℂ) 1) ∩
        (fun w => ‖coordinateToEuclidean (F w)‖) ⁻¹' Iic (2 * ρ + R)) := by
      ext w; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hclW_sub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [hcl_eq]
    exact isClosed_closure.inter (hcontN.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic)
  have hKW_sub_ball : K_W ⊆ ball (0 : ℂ) 1 := by
    intro w ⟨hwCl, hwNorm⟩
    have hwClB : w ∈ closedBall (0 : ℂ) 1 := hclW_sub hwCl
    rw [mem_ball_zero_iff]
    by_contra hge
    have hnorm1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hwClB) (not_lt.mp hge)
    have hwS : w ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hnorm1
    have hwNotNear : w ∉ Near := fun hwN => by
      have hwOut : w ∈ param_disk_minp_outside C_big := hNear_out hwN
      have hopenOut : IsOpen (param_disk_minp_outside C_big) :=
        param_disk_minp_outside_isOpen hC_big
      obtain ⟨y, hyOut, hyW⟩ := mem_closure_iff.mp hwCl _ hopenOut hwOut
      exact Set.disjoint_left.mp (param_disk_minp_disjoint_inside_outside C_big) hyW hyOut
    have hRf_le := farBound w hwS hwNotNear
    linarith [hR_Rf]
  let K_trap : Set ℂ := K_W ∪ ((fun s => ((ν s).proj : ℂ)) '' Icc a b)
  have hKtrap_comp : IsCompact K_trap :=
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hKW_closed (fun _ hw => hclW_sub hw.1)).union
      (isCompact_Icc.image hγ_cont)
  have hKtrap_sub : K_trap ⊆ ball (0 : ℂ) 1 :=
    union_subset hKW_sub_ball (fun _ ⟨s, _, hs⟩ => hs ▸ (ν s).proj.2)
  have hKtrap_ne : K_trap.Nonempty := ⟨((ν a).proj : ℂ), Or.inr ⟨a, left_mem_Icc.mpr hab.le, rfl⟩⟩
  obtain ⟨z_m, hz_m, hmax_m⟩ := hKtrap_comp.exists_isMaxOn hKtrap_ne continuous_norm.continuousOn
  have hzm_lt1 : ‖z_m‖ < 1 := mem_ball_zero_iff.mp (hKtrap_sub hz_m)
  set ra : ℝ := (max ‖z_m‖ 0 + 1) / 2
  set ra' : ℝ := (ra + 1) / 2
  set rb : ℝ := (ra' + 1) / 2
  have hra_pos : 0 < ra := by dsimp [ra]; linarith [le_max_right ‖z_m‖ 0]
  have hra_lt1 : ra < 1 := by dsimp [ra]; linarith [max_lt hzm_lt1 zero_lt_one]
  have hra_ra' : ra < ra' := by dsimp [ra']; linarith
  have hra'_lt1 : ra' < 1 := by dsimp [ra']; linarith
  have hra'_rb : ra' < rb := by dsimp [rb]; linarith
  have hrb1 : rb < 1 := by dsimp [rb]; linarith
  have hra'_pos : 0 < ra' := hra_pos.trans hra_ra'
  have hKtrap_ra : K_trap ⊆ ball (0 : ℂ) ra := fun w hw => by
    rw [mem_ball_zero_iff]
    have h1 : ‖w‖ ≤ ‖z_m‖ := hmax_m hw
    have h2 : ‖z_m‖ < ra := by dsimp [ra]; linarith [le_max_left ‖z_m‖ 0, max_lt hzm_lt1 zero_lt_one]
    exact lt_of_le_of_lt h1 h2
  -- 2. Complete `g` to `gtilde` on `cm1OpenDisk rb` agreeing with `g` on `ball 0 ra'`!
  obtain ⟨gtilde, hagree, _, hgt_compact, _⟩ :=
    cm1_conformal_disk_complete_nonpositive g hlam_sm hlam_pos hconf hnonpos hra'_pos hra'_rb hrb1
  have _ : LocallyCompactSpace (cm1OpenDisk rb) := isOpen_ball.locallyCompactSpace
  let cm1CCDiskSigma : SigmaCompactSpace (cm1OpenDisk rb) := inferInstance
  have hgt_full : ∀ (x : cm1OpenDisk rb) (v : TangentSpace 𝓘(ℝ,ℂ) x),
      v ∈ Exponential.expDomain gtilde x :=
    cm1_expDomain_eq_univ_of_compact gtilde hgt_compact
  -- 3. Fix `s₀ ∈ [0, L]` and analyze the complete `gtilde`-geodesic `σ̃ t = expMap gtilde p₀ (t • v₀)`.
  intro s₀ hs₀
  have hs₀_ab : s₀ ∈ Ioo a b := ⟨lt_of_lt_of_le ha0 hs₀.1, lt_of_le_of_lt hs₀.2 hLb⟩
  obtain ⟨θ₀, hθ₀_mid, hγs₀_eq⟩ := hγ_mid s₀ hs₀
  have hp₀_ra : ((ν s₀).proj : ℂ) ∈ ball (0 : ℂ) ra :=
    hKtrap_ra (Or.inr ⟨s₀, Ioo_subset_Icc_self hs₀_ab, rfl⟩)
  let p₀ : cm1OpenDisk rb := ⟨((ν s₀).proj : ℂ), ball_subset_ball (hra_ra'.trans hra'_rb).le hp₀_ra⟩
  let v₀ : ℂ := (ν s₀).snd
  have hv₀_gt : gtilde.inner p₀ v₀ v₀ = 1 := by
    rw [hagree p₀ (ball_subset_ball hra_ra'.le hp₀_ra) v₀ v₀]
    exact curve.unit s₀
  let σ_gt : ℝ → cm1OpenDisk rb := fun t => Exponential.expMap gtilde p₀ (t • v₀)
  have hσ_gt_cont : Continuous (fun t : ℝ => (σ_gt t).1) := by
    let ν_c : ℝ → TangentBundle 𝓘(ℝ,ℂ) (cm1OpenDisk rb) := fun _ => TotalSpace.mk' ℂ p₀ v₀
    have hsm : ∀ t : ℝ, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ σ_gt t := fun t => by
      have hz : polarParameterCLM (t, 0) ∈ almostFlatFermiChartDomain gtilde ν_c := by
        rw [almost_flat_fermi_chart_mem_domain_iff]; exact hgt_full p₀ _
      exact almost_flat_fermi_chart_ray_smooth gtilde (contMDiff_const : ContMDiff _ _ _ ν_c) hz
    exact continuous_subtype_val.comp (continuous_iff_continuousAt.mpr fun t => (hsm t).continuousAt)
  have hσ_gt0 : (σ_gt 0).1 = ((ν s₀).proj : ℂ) := by
    have hz : (0 : ℝ) • (v₀ : TangentSpace 𝓘(ℝ,ℂ) p₀) = (0 : TangentSpace 𝓘(ℝ,ℂ) p₀) := zero_smul ℝ _
    change (Exponential.expMap gtilde p₀ ((0 : ℝ) • (v₀ : TangentSpace 𝓘(ℝ,ℂ) p₀))).1 = _
    rw [hz, Exponential.expMap_zero]
  -- Helper A: If `σ_gt` stays in `W` on `(0, T)` (`0 < T ≤ R`), then `σ_gt([0, T]) ⊆ ball 0 ra` and `var ≤ T`!
  have hstay_ra : ∀ T : ℝ, 0 < T → T ≤ R → (∀ t ∈ Ioo 0 T, (σ_gt t).1 ∈ W) →
      (∀ t ∈ Icc 0 T, (σ_gt t).1 ∈ ball (0 : ℂ) ra) ∧
      eVariationOn (fun t => coordinateToEuclidean (F (σ_gt t).1)) (Icc 0 T) ≤ ENNReal.ofReal T := by
    intro T hTpos hTR hWin
    have hall_ra : ∀ t ∈ Icc 0 T, (σ_gt t).1 ∈ ball (0 : ℂ) ra := by
      by_contra hnot
      push Not at hnot
      let S_out : Set ℝ := Icc 0 T ∩ (fun t => (σ_gt t).1) ⁻¹' (ball (0 : ℂ) ra)ᶜ
      have hSout_ne : S_out.Nonempty := by obtain ⟨t, ht, hnt⟩ := hnot; exact ⟨t, ht, hnt⟩
      have hSout_cl : IsClosed S_out := isClosed_Icc.inter (isOpen_ball.isClosed_compl.preimage hσ_gt_cont)
      have hSout_bdd : BddBelow S_out := ⟨0, fun _ ht => ht.1.1⟩
      set t_out : ℝ := sInf S_out
      have ht_mem : t_out ∈ S_out := hSout_cl.csInf_mem hSout_ne hSout_bdd
      have ht_pos : 0 < t_out := by
        rcases ht_mem.1.1.eq_or_lt with h0 | hlt
        · exfalso; exact ht_mem.2 (by dsimp only; rw [← h0, hσ_gt0]; exact hp₀_ra)
        · exact hlt
      have hlt_ra' : ∀ t ∈ Icc 0 t_out, (σ_gt t).1 ∈ ball (0 : ℂ) ra' := by
        intro t ht
        rcases ht.2.eq_or_lt with rfl | hlt
        · have hcl : (σ_gt t_out).1 ∈ closedBall (0 : ℂ) ra := by
            refine isClosed_closedBall.mem_of_tendsto
              (hσ_gt_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_out))) ?_
            filter_upwards [Ioo_mem_nhdsLT ht_pos] with τ hτ
            have hτ_ra : (σ_gt τ).1 ∈ ball (0 : ℂ) ra := by
              by_contra hn
              have hle := csInf_le hSout_bdd ⟨⟨hτ.1.le, hτ.2.le.trans ht_mem.1.2⟩, hn⟩
              linarith [hτ.2]
            exact ball_subset_closedBall hτ_ra
          exact closedBall_subset_ball hra_ra' hcl
        · have ht_ra : (σ_gt t).1 ∈ ball (0 : ℂ) ra := by
            by_contra hn
            have hle := csInf_le hSout_bdd ⟨⟨ht.1, ht.2.trans ht_mem.1.2⟩, hn⟩
            linarith
          exact ball_subset_ball hra_ra'.le ht_ra
      have hvar_out := cm1_unit_speed_geodesic_eVariationOn_le hrb1 g gtilde hagree hgt_full hY_sm
        hY_iso hv₀_gt ht_pos.le hlt_ra'
      have hed := eVariationOn.edist_le (fun t : ℝ => coordinateToEuclidean
        (Y ⟨(σ_gt t).1, ball_subset_ball hrb1.le (σ_gt t).2⟩)) (left_mem_Icc.mpr ht_pos.le)
        (right_mem_Icc.mpr ht_pos.le)
      have hdist_le : dist (coordinateToEuclidean (F (σ_gt 0).1)) (coordinateToEuclidean (F (σ_gt t_out).1)) ≤ t_out := by
        have h1 : edist (coordinateToEuclidean (F (σ_gt 0).1)) (coordinateToEuclidean (F (σ_gt t_out).1)) ≤
            ENNReal.ofReal t_out := by
          have heq0 : F (σ_gt 0).1 = Y ⟨(σ_gt 0).1, ball_subset_ball hrb1.le (σ_gt 0).2⟩ :=
            hFY ⟨(σ_gt 0).1, ball_subset_ball hrb1.le (σ_gt 0).2⟩
          have heqt : F (σ_gt t_out).1 = Y ⟨(σ_gt t_out).1, ball_subset_ball hrb1.le (σ_gt t_out).2⟩ :=
            hFY ⟨(σ_gt t_out).1, ball_subset_ball hrb1.le (σ_gt t_out).2⟩
          rw [heq0, heqt]; exact hed.trans hvar_out
        rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff ht_pos.le] at h1
      have hnorm_le : ‖coordinateToEuclidean (F (σ_gt t_out).1)‖ ≤ 2 * ρ + R := by
        have htri := norm_sub_norm_le (coordinateToEuclidean (F (σ_gt t_out).1))
          (coordinateToEuclidean (F (σ_gt 0).1))
        rw [← dist_eq_norm, dist_comm] at htri
        have h0_le : ‖coordinateToEuclidean (F (σ_gt 0).1)‖ ≤ 2 * ρ := by
          rw [hσ_gt0, hFY (ν s₀).proj]; exact hball s₀ hs₀
        linarith [ht_mem.1.2]
      have hclW_mem : (σ_gt t_out).1 ∈ closure W := by
        refine isClosed_closure.mem_of_tendsto
          (hσ_gt_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_out))) ?_
        filter_upwards [Ioo_mem_nhdsLT ht_pos] with τ hτ
        exact subset_closure (hWin τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht_mem.1.2⟩)
      exact ht_mem.2 (hKtrap_ra (Or.inl ⟨hclW_mem, hnorm_le⟩))
    refine ⟨hall_ra, ?_⟩
    have hvar := cm1_unit_speed_geodesic_eVariationOn_le hrb1 g gtilde hagree hgt_full hY_sm hY_iso
      hv₀_gt hTpos.le (fun t ht => ball_subset_ball hra_ra'.le (hall_ra t ht))
    have hcongr : ∀ t ∈ Icc 0 T, coordinateToEuclidean (F (σ_gt t).1) =
        coordinateToEuclidean (Y ⟨(σ_gt t).1, ball_subset_ball hrb1.le (σ_gt t).2⟩) := fun t _ =>
      congrArg coordinateToEuclidean (hFY ⟨(σ_gt t).1, ball_subset_ball hrb1.le (σ_gt t).2⟩)
    rwa [param_disk_cross_eVariationOn_congr hcongr]
  -- Helper B: `σ_gt` enters `W` on `(0, δ]` for some `0 < δ < R`!
  obtain ⟨δ_in, hδ_in_pos, hδ_in⟩ := hpos_inW s₀ hs₀
  have hσ_small_ra' : ∀ᶠ t in 𝓝 (0 : ℝ), (σ_gt t).1 ∈ ball (0 : ℂ) ra' :=
    hσ_gt_cont.continuousAt.eventually
      (by dsimp only; rw [hσ_gt0]; exact isOpen_ball.mem_nhds (ball_subset_ball hra_ra'.le hp₀_ra))
  obtain ⟨δ_ra, hδ_ra_pos, hδ_ra⟩ := Metric.mem_nhds_iff.mp hσ_small_ra'
  set δ : ℝ := min (min (δ_in / 2) (δ_ra / 2)) (R / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ_in_pos) (half_pos hδ_ra_pos)) (half_pos hR0)
  have hδ_ltR : δ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδ_inW : ∀ t ∈ Ioc 0 δ, (σ_gt t).1 ∈ W := by
    intro t ht
    have hstay_δ : ∀ τ ∈ Icc (0 : ℝ) δ, (σ_gt τ).1 ∈ ball (0 : ℂ) ra' := fun τ hτ =>
      hδ_ra (mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
        have hle : δ ≤ δ_ra / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [hτ.2]))
    have hlift := cm1_expMap_mem_expDomain_of_agree_on_openDisk hra'_rb hrb1 g gtilde hagree
      hδ_pos.le (hgt_full p₀ _) hstay_δ
    have heq := (hlift t ⟨ht.1.le, ht.2⟩).2
    have hle_in : δ ≤ δ_in / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hlt_in : t < δ_in := by linarith [ht.2, hδ_in_pos]
    have hin := (hδ_in t ⟨ht.1, hlt_in⟩).2
    rwa [← heq]
  -- Helper C: `σ_gt` NEVER hits `C_big` on `[δ, R]`, hence stays in `W` on `(0, R]`!
  have hno_hit : ∀ t ∈ Icc δ R, (σ_gt t).1 ∉ C_big := by
    by_contra hhit
    push Not at hhit
    let S_hit : Set ℝ := Icc δ R ∩ (fun t => (σ_gt t).1) ⁻¹' C_big
    have hShit_ne : S_hit.Nonempty := by obtain ⟨t, ht, hmem⟩ := hhit; exact ⟨t, ht, hmem⟩
    have hShit_cl : IsClosed S_hit := isClosed_Icc.inter ((param_disk_minp_isClosed hC_big).preimage hσ_gt_cont)
    have hShit_bdd : BddBelow S_hit := ⟨δ, fun _ ht => ht.1.1⟩
    set T₁ : ℝ := sInf S_hit
    have hT₁_mem : T₁ ∈ S_hit := hShit_cl.csInf_mem hShit_ne hShit_bdd
    have hT₁_gtδ : δ < T₁ := by
      rcases hT₁_mem.1.1.eq_or_lt with hEq | hlt
      · exfalso
        exact param_disk_minp_inside_not_mem (hδ_inW δ ⟨hδ_pos, le_rfl⟩) (hEq ▸ hT₁_mem.2)
      · exact hlt
    have hT₁_pos : 0 < T₁ := hδ_pos.trans hT₁_gtδ
    have hT₁_inW : ∀ t ∈ Ioo 0 T₁, (σ_gt t).1 ∈ W := by
      intro t ht
      by_cases htδ : t ≤ δ
      · exact hδ_inW t ⟨ht.1, htδ⟩
      · push Not at htδ
        have hoff : Disjoint ((fun τ => (σ_gt τ).1) '' Icc δ t) C_big := by
          rw [Set.disjoint_left]
          rintro _ ⟨τ, hτ, rfl⟩ hmem
          have hle := csInf_le hShit_bdd ⟨⟨hτ.1, hτ.2.trans (ht.2.le.trans hT₁_mem.1.2)⟩, hmem⟩
          linarith [hτ.2, ht.2]
        exact param_disk_minp_subset_inside (isPreconnected_Icc.image _ hσ_gt_cont.continuousOn) hoff
          ⟨δ, left_mem_Icc.mpr htδ.le, rfl⟩ (hδ_inW δ ⟨hδ_pos, le_rfl⟩)
          ⟨t, right_mem_Icc.mpr htδ.le, rfl⟩
    obtain ⟨hT₁_ra, hT₁_var⟩ := hstay_ra T₁ hT₁_pos hT₁_mem.1.2 hT₁_inW
    have hmaps : MapsTo (fun t => (σ_gt t).1) (Icc 0 T₁) (closedBall (0 : ℂ) 1) := fun t ht =>
      ball_subset_closedBall (ball_subset_ball (hra_ra'.trans (hra'_rb.trans hrb1)).le (hT₁_ra t ht))
    -- Split on which piece of `C_big = σ iL ∪ φ({ρ} × [θ' iL, θ' iR]) ∪ σ iR ∪ α iL iR` we hit!
    rcases param_disk_cross_mem_loop.mp hT₁_mem.2 with hσL | ⟨x, ⟨hx1, hx2⟩, hxeq⟩ | hσR | hαLR
    · -- Hit `σ iL` ⇒ contradicts `param_disk_cross_II36`!
      have hII36 := param_disk_cross_II36 H farBound nearLow (by omega : 1 ≤ M) low gap₁ order
        gap₂ high hθ₀_mid hT₁_pos hσ_gt_cont.continuousOn hmaps (hσ_gt0.trans hγs₀_eq) hT₁_inW
        (Or.inl (Or.inl hσL))
      have h0_norm : ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖ ≤ 2 * ρ := by
        rw [← hγs₀_eq, hFY (ν s₀).proj]; exact hball s₀ hs₀
      have hmin_gt : R < min (((M : ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖) :=
        lt_min (by linarith [hR_M, ρpos]) (by linarith [hR_Rf, h0_norm])
      have hlt : ENNReal.ofReal T₁ <
          ENNReal.ofReal (min (((M : ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖)) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_trans hR0 hmin_gt)).mpr (lt_of_le_of_lt hT₁_mem.1.2 hmin_gt)
      exact not_le_of_gt hlt (hII36.trans hT₁_var)
    · -- Hit `φ (ρ, x.2)` with `x.2 ∈ [θ' iL, θ' iR]`!
      have hx1_eq : x.1 = ρ := mem_singleton_iff.mp hx1
      have hT₁_eq : (σ_gt T₁).1 = φ (ρ, x.2) := by dsimp only at hxeq; rw [← hxeq, ← hx1_eq]
      by_cases hLwing : x.2 ≤ 2 * Real.pi * iL + Real.pi
      · have hwing := cm1_crosscut_wing_return_length H hM low gap₁ order gap₂ high hθ₀_mid
          hT₁_pos hσ_gt_cont.continuousOn hmaps (hσ_gt0.trans hγs₀_eq) hT₁_inW
          (Or.inl ⟨hx2.1, hLwing⟩) hT₁_eq
        have hlt : ENNReal.ofReal T₁ < ENNReal.ofReal (((M : ℝ) - 2) * ρ) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_trans hR0 hR_M)).mpr (lt_of_le_of_lt hT₁_mem.1.2 hR_M)
        exact not_le_of_gt hlt (hwing.trans hT₁_var)
      · by_cases hRwing : 2 * Real.pi * iR - Real.pi ≤ x.2
        · have hwing := cm1_crosscut_wing_return_length H hM low gap₁ order gap₂ high hθ₀_mid
            hT₁_pos hσ_gt_cont.continuousOn hmaps (hσ_gt0.trans hγs₀_eq) hT₁_inW
            (Or.inr ⟨hRwing, hx2.2⟩) hT₁_eq
          have hlt : ENNReal.ofReal T₁ < ENNReal.ofReal (((M : ℝ) - 2) * ρ) :=
            (ENNReal.ofReal_lt_ofReal_iff (lt_trans hR0 hR_M)).mpr (lt_of_le_of_lt hT₁_mem.1.2 hR_M)
          exact not_le_of_gt hlt (hwing.trans hT₁_var)
        · -- Interior return `x.2 ∈ (2π iL + π, 2π iR - π)` ⇒ contradicts `cm1_no_normal_geodesic_return_on_disk`!
          have hx_int : (σ_gt T₁).1 ∈ φ '' ({ρ} ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)) :=
            ⟨(ρ, x.2), ⟨mem_singleton ρ, not_le.mp hLwing, not_le.mp hRwing⟩, hT₁_eq.symm⟩
          rw [← hγ_img] at hx_int
          obtain ⟨s₁, hs₁_ab, hs₁_eq⟩ := hx_int
          have hlift := cm1_expMap_mem_expDomain_of_agree_on_openDisk hra'_rb hrb1 g gtilde hagree
            hT₁_pos.le (hgt_full p₀ _) (fun t ht => ball_subset_ball hra_ra'.le (hT₁_ra t ht))
          have hlift_eq : ∀ t ∈ Icc (0 : ℝ) T₁,
              (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1 = (σ_gt t).1 := fun t ht =>
            (hlift t ht).2
          exact cm1_no_normal_geodesic_return_on_disk g hlam_sm hlam_pos hconf hnonpos hY_sm hY_iso
            curve hab hγ_inj hcurv_pos hC_big hγ_sub_Cbig hneg_outside hs₀_ab hs₁_ab hT₁_pos
            (fun t ht => (hlift t ht).1)
            (fun t ht => by rw [hlift_eq t (Ioo_subset_Icc_self ht)]; exact hT₁_inW t ht)
            (Subtype.ext ((hlift_eq T₁ (right_mem_Icc.mpr hT₁_pos.le)).trans hs₁_eq.symm))
    · -- Hit `σ iR` ⇒ contradicts `param_disk_cross_II36`!
      have hII36 := param_disk_cross_II36 H farBound nearLow (by omega : 1 ≤ M) low gap₁ order
        gap₂ high hθ₀_mid hT₁_pos hσ_gt_cont.continuousOn hmaps (hσ_gt0.trans hγs₀_eq) hT₁_inW
        (Or.inl (Or.inr hσR))
      have h0_norm : ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖ ≤ 2 * ρ := by
        rw [← hγs₀_eq, hFY (ν s₀).proj]; exact hball s₀ hs₀
      have hmin_gt : R < min (((M : ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖) :=
        lt_min (by linarith [hR_M, ρpos]) (by linarith [hR_Rf, h0_norm])
      have hlt : ENNReal.ofReal T₁ <
          ENNReal.ofReal (min (((M : ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖)) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_trans hR0 hmin_gt)).mpr (lt_of_le_of_lt hT₁_mem.1.2 hmin_gt)
      exact not_le_of_gt hlt (hII36.trans hT₁_var)
    · -- Hit `α iL iR` ⇒ contradicts `param_disk_cross_II36`!
      have hII36 := param_disk_cross_II36 H farBound nearLow (by omega : 1 ≤ M) low gap₁ order
        gap₂ high hθ₀_mid hT₁_pos hσ_gt_cont.continuousOn hmaps (hσ_gt0.trans hγs₀_eq) hT₁_inW
        (Or.inr hαLR)
      have h0_norm : ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖ ≤ 2 * ρ := by
        rw [← hγs₀_eq, hFY (ν s₀).proj]; exact hball s₀ hs₀
      have hmin_gt : R < min (((M : ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖) :=
        lt_min (by linarith [hR_M, ρpos]) (by linarith [hR_Rf, h0_norm])
      have hlt : ENNReal.ofReal T₁ <
          ENNReal.ofReal (min (((M : ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖)) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_trans hR0 hmin_gt)).mpr (lt_of_le_of_lt hT₁_mem.1.2 hmin_gt)
      exact not_le_of_gt hlt (hII36.trans hT₁_var)
  -- 4. Conclude `σ_gt` stays in `W` on `(0, R]`, stays in `ball 0 ra` on `[0, R]`, and lifts back to `g`!
  have hall_inW : ∀ t ∈ Ioc 0 R, (σ_gt t).1 ∈ W := by
    intro t ht
    by_cases htδ : t ≤ δ
    · exact hδ_inW t ⟨ht.1, htδ⟩
    · push Not at htδ
      have hoff : Disjoint ((fun τ => (σ_gt τ).1) '' Icc δ t) C_big := by
        rw [Set.disjoint_left]
        rintro _ ⟨τ, hτ, rfl⟩ hmem
        exact hno_hit τ ⟨hτ.1, hτ.2.trans ht.2⟩ hmem
      exact param_disk_minp_subset_inside (isPreconnected_Icc.image _ hσ_gt_cont.continuousOn) hoff
        ⟨δ, left_mem_Icc.mpr htδ.le, rfl⟩ (hδ_inW δ ⟨hδ_pos, le_rfl⟩)
        ⟨t, right_mem_Icc.mpr htδ.le, rfl⟩
  obtain ⟨hall_ra, _⟩ := hstay_ra R hR0 le_rfl (fun t ht => hall_inW t ⟨ht.1, ht.2.le⟩)
  have hliftR := cm1_expMap_mem_expDomain_of_agree_on_openDisk hra'_rb hrb1 g gtilde hagree
    hR0.le (hgt_full p₀ _) (fun t ht => ball_subset_ball hra_ra'.le (hall_ra t ht))
  have hliftR_eq : ∀ t ∈ Icc (0 : ℝ) R,
      (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1 = (σ_gt t).1 := fun t ht =>
    (hliftR t ht).2
  intro t ht
  refine ⟨(hliftR t ht).1, fun htpos => ?_, ?_⟩
  · rw [hliftR_eq t ht]; exact hall_inW t ⟨htpos, ht.2⟩
  · have hvar_t := cm1_unit_speed_geodesic_eVariationOn_le hrb1 g gtilde hagree hgt_full hY_sm hY_iso
      hv₀_gt ht.1 (fun τ hτ => ball_subset_ball hra_ra'.le (hall_ra τ ⟨hτ.1, hτ.2.trans ht.2⟩))
    have hcongr : ∀ τ ∈ Icc 0 t,
        coordinateToEuclidean (F (Exponential.expMap g (ν s₀).proj (τ • (ν s₀).snd)).1) =
        coordinateToEuclidean (Y ⟨(σ_gt τ).1, ball_subset_ball hrb1.le (σ_gt τ).2⟩) := fun τ hτ => by
      have hτR : τ ∈ Icc 0 R := ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [hliftR_eq τ hτR, hFY ⟨(σ_gt τ).1, ball_subset_ball hrb1.le (σ_gt τ).2⟩]
    rwa [param_disk_cross_eVariationOn_congr hcongr]

/-! ## 4. Boundary-distance lower bound at every outward Fermi-strip point -/

/-- For every point `p` reached from `φ (ρ, θ₀)` (`θ₀ ∈ [2π kM, 2π kP]`) by a curve `πp` inside
`Σ(iL, iR)` of variation `≤ R`, every closed-disk path from `p` to `sphere 0 1` has Euclidean
variation at least
`min (((M : ℝ) - 1) * ρ - R) (min (Rf - (2 * ρ + R)) (min (ρ / 2) (min (ρ / 2 - a) (7 * ρ / 12 - a))))`. -/
theorem cm1_crosscut_strip_boundary_distance
    {F : ℂ → Fin 3 → ℝ} (continuousF : ContinuousOn F (closedBall (0 : ℂ) 1))
    (harmonic₁ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => F w 0) z)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {θη : ℝ} {K Near : Set ℂ}
    {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α : ℤ → ℤ → Set ℂ}
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α)
    (nearSub : Near ⊆ sphere (0 : ℂ) 1) (connNear : IsPreconnected Near)
    {a Rf : ℝ} (nearSlab : ∀ w ∈ Near, |F w 0| ≤ a) (ha : a < 3 * ρ / 4)
    (farBound : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖coordinateToEuclidean (F w)‖)
    {iL iR kM kP : ℤ} {M : ℕ} (hM : 1 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ iR) (high : iR ≤ (m₀ : ℤ) - 1)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP))
    (h0_norm : ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖ ≤ 2 * ρ)
    {u_ray : ℝ → ℂ} {t₀ R : ℝ} (ht₀ : 0 < t₀) (ht₀R : t₀ ≤ R)
    (hray_cont : ContinuousOn u_ray (Icc 0 t₀))
    (hray_disk : MapsTo u_ray (Icc 0 t₀) (closedBall (0 : ℂ) 1))
    (hray0 : u_ray 0 = φ (ρ, θ₀))
    (hray_inW : ∀ τ ∈ Ioc 0 t₀,
      u_ray τ ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    (hray_var : eVariationOn (fun τ => coordinateToEuclidean (F (u_ray τ))) (Icc 0 t₀) ≤
      ENNReal.ofReal R)
    {q : ℂ} (hqS : q ∈ sphere (0 : ℂ) 1) (μ : Path (u_ray t₀) q)
    (hμ_disk : ∀ τ, μ τ ∈ closedBall (0 : ℂ) 1) :
    ENNReal.ofReal (min (((M : ℝ) - 1) * ρ - R)
        (min (Rf - (2 * ρ + R)) (min (ρ / 2) (min (ρ / 2 - a) (7 * ρ / 12 - a))))) ≤
      eVariationOn (fun τ => coordinateToEuclidean (F (μ τ))) univ := by
  have hLR : iL < iR := by omega
  have hL1 : iL ≤ (m₀ : ℤ) - 1 := by omega
  have hR0' : (0 : ℤ) ≤ iR := by omega
  have hnearLow : ∀ w ∈ Near, F w 0 ≤ 3 * ρ / 4 := fun w hw =>
    ((le_abs_self _).trans (nearSlab w hw)).trans ha.le
  let C_big : Set ℂ := param_disk_cross_loop φ ρ σ θ' α iL iR
  let W : Set ℂ := param_disk_minp_inside C_big
  have hC_big : param_disk_minp_jordan C_big := param_disk_cross_loop_jordan H low hLR high
  have hC_sub : C_big ⊆ closedBall (0 : ℂ) 1 := param_disk_cross_loop_subset H low hLR high
  -- Bound `‖F (u_ray t₀)‖ ≤ 2 * ρ + R`
  have hp_norm : ‖coordinateToEuclidean (F (u_ray t₀))‖ ≤ 2 * ρ + R := by
    have hed := (eVariationOn.edist_le (fun τ => coordinateToEuclidean (F (u_ray τ)))
      (left_mem_Icc.mpr ht₀.le) (right_mem_Icc.mpr ht₀.le)).trans hray_var
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (ht₀.le.trans ht₀R), hray0] at hed
    have htri := norm_sub_norm_le (coordinateToEuclidean (F (u_ray t₀)))
      (coordinateToEuclidean (F (φ (ρ, θ₀))))
    rw [← dist_eq_norm, dist_comm] at htri
    linarith
  -- Find first exit `T₁ ∈ (0, 1]` of `μ.extend` from `W`!
  let V : ℝ → ℂ := μ.extend
  have hV_cont : Continuous V := μ.continuous_extend
  have hV_val : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), V τ = μ ⟨τ, hτ⟩ := fun τ hτ => μ.extend_extends' ⟨τ, hτ⟩
  have hLV : eVariationOn (fun τ => coordinateToEuclidean (F (μ τ))) univ =
      eVariationOn (fun τ => coordinateToEuclidean (F (V τ))) (Icc 0 1) :=
    param_disk_cross_path_eVariationOn μ (fun w => coordinateToEuclidean (F w))
  let S_exit : Set ℝ := Icc 0 1 ∩ V ⁻¹' C_big
  have hSexit_cl : IsClosed S_exit := isClosed_Icc.inter ((param_disk_minp_isClosed hC_big).preimage hV_cont)
  have hSexit_bdd : BddBelow S_exit := ⟨0, fun _ h => h.1.1⟩
  have hSexit_ne : S_exit.Nonempty := by
    by_contra hempty
    have hoff : Disjoint (V '' Icc 0 1) C_big := by
      rw [Set.disjoint_left]; rintro _ ⟨τ, hτ, rfl⟩ hm; exact hempty ⟨τ, hτ, hm⟩
    have hq_inW : q ∈ W := by
      have hsub := param_disk_minp_subset_inside (isPreconnected_Icc.image V hV_cont.continuousOn) hoff
        ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩ (by rw [show V 0 = u_ray t₀ from μ.extend_zero]; exact hray_inW t₀ ⟨ht₀, le_rfl⟩)
        ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
      rwa [show V 1 = q from μ.extend_one] at hsub
    have h1 := mem_ball_zero_iff.mp (param_disk_minp_inside_subset_ball hC_sub hq_inW)
    rw [mem_sphere_zero_iff_norm.mp hqS] at h1
    exact lt_irrefl _ h1
  set T₁ : ℝ := sInf S_exit
  have hT₁_mem : T₁ ∈ S_exit := hSexit_cl.csInf_mem hSexit_ne hSexit_bdd
  have hT₁_pos : 0 < T₁ := by
    rcases hT₁_mem.1.1.eq_or_lt with h0 | hlt
    · exfalso
      have hm : V T₁ ∈ C_big := hT₁_mem.2
      rw [← h0, show V 0 = u_ray t₀ from μ.extend_zero] at hm
      exact param_disk_minp_inside_not_mem (hray_inW t₀ ⟨ht₀, le_rfl⟩) hm
    · exact hlt
  have hV_inW : ∀ τ ∈ Ico 0 T₁, V τ ∈ W := by
    intro τ hτ
    have hoff : Disjoint (V '' Icc 0 τ) C_big := by
      rw [Set.disjoint_left]; rintro _ ⟨s, hs, rfl⟩ hm
      have hle := csInf_le hSexit_bdd ⟨⟨hs.1, hs.2.trans (hτ.2.le.trans hT₁_mem.1.2)⟩, hm⟩
      linarith [hs.2, hτ.2]
    exact param_disk_minp_subset_inside (isPreconnected_Icc.image V hV_cont.continuousOn) hoff
      ⟨0, left_mem_Icc.mpr hτ.1, rfl⟩ (by rw [show V 0 = u_ray t₀ from μ.extend_zero]; exact hray_inW t₀ ⟨ht₀, le_rfl⟩)
      ⟨τ, right_mem_Icc.mpr hτ.1, rfl⟩
  -- Helper for the `σ iL ∪ σ iR ∪ α iL iR` exit via `param_disk_cross_II36`!
  have hExit_II36 : V T₁ ∈ σ iL ∪ σ iR ∪ α iL iR →
      ENNReal.ofReal (min (((M : ℝ) - 1) * ρ - R) (Rf - (2 * ρ + R))) ≤
        eVariationOn (fun τ => coordinateToEuclidean (F (μ τ))) univ := by
    intro hfin
    let Ψ : ℝ → ℂ := fun s => if s ≤ t₀ then u_ray s else V (s - t₀)
    have hΨ_cont : ContinuousOn Ψ (Icc 0 (t₀ + T₁)) := by
      have h1 : ContinuousOn (fun s => if s ≤ t₀ then u_ray s else V (s - t₀)) (Icc 0 t₀) :=
        hray_cont.congr fun s hs => by simp [hs.2]
      have h2 : ContinuousOn (fun s => if s ≤ t₀ then u_ray s else V (s - t₀)) (Icc t₀ (t₀ + T₁)) := by
        refine (hV_cont.comp (continuous_sub_right t₀)).continuousOn.congr fun s hs => ?_
        rcases hs.1.eq_or_lt with rfl | hgt
        · simp [show V 0 = u_ray t₀ from μ.extend_zero]
        · simp [not_le.mpr hgt]
      have hunion : Icc (0 : ℝ) (t₀ + T₁) = Icc 0 t₀ ∪ Icc t₀ (t₀ + T₁) :=
        (Icc_union_Icc_eq_Icc ht₀.le (by linarith)).symm
      rw [hunion]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hΨ_disk : MapsTo Ψ (Icc 0 (t₀ + T₁)) (closedBall (0 : ℂ) 1) := by
      intro s hs
      by_cases hle : s ≤ t₀
      · simp only [Ψ, hle, ↓reduceIte]; exact hray_disk ⟨hs.1, hle⟩
      · simp only [Ψ, hle, ↓reduceIte]
        have hsI : s - t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2, hT₁_mem.1.2]⟩
        rw [hV_val (s - t₀) hsI]; exact hμ_disk _
    have hΨ0 : Ψ 0 = φ (ρ, θ₀) := by simp [Ψ, ht₀.le, hray0]
    have hΨ_inW : ∀ s ∈ Ioo 0 (t₀ + T₁), Ψ s ∈ W := by
      intro s hs
      by_cases hle : s ≤ t₀
      · simp only [Ψ, hle, ↓reduceIte]; exact hray_inW s ⟨hs.1, hle⟩
      · simp only [Ψ, hle, ↓reduceIte]; exact hV_inW (s - t₀) ⟨by linarith, by linarith [hs.2]⟩
    have hΨ_end : Ψ (t₀ + T₁) ∈ σ iL ∪ σ iR ∪ α iL iR := by
      have hgt : ¬ t₀ + T₁ ≤ t₀ := by linarith
      simpa only [Ψ, hgt, ↓reduceIte, add_sub_cancel_left] using hfin
    have hII36 := param_disk_cross_II36 H farBound hnearLow hM low gap₁ order gap₂ high hθ₀
      (by linarith : 0 < t₀ + T₁) hΨ_cont hΨ_disk hΨ0 hΨ_inW hΨ_end
    have hsplit := param_disk_cross_eVariationOn_split (fun s => coordinateToEuclidean (F (Ψ s)))
      ht₀.le (by linarith : t₀ ≤ t₀ + T₁)
    have hp1 : eVariationOn (fun s => coordinateToEuclidean (F (Ψ s))) (Icc 0 t₀) =
        eVariationOn (fun s => coordinateToEuclidean (F (u_ray s))) (Icc 0 t₀) :=
      param_disk_cross_eVariationOn_congr fun s hs => by simp [Ψ, hs.2]
    have hp2 : eVariationOn (fun s => coordinateToEuclidean (F (Ψ s))) (Icc t₀ (t₀ + T₁)) =
        eVariationOn (fun s => coordinateToEuclidean (F (V s))) (Icc 0 T₁) := by
      have hc : eVariationOn (fun s => coordinateToEuclidean (F (Ψ s))) (Icc t₀ (t₀ + T₁)) =
          eVariationOn (fun s => coordinateToEuclidean (F (V (s - t₀)))) (Icc t₀ (t₀ + T₁)) :=
        param_disk_cross_eVariationOn_congr fun s hs => by
          rcases hs.1.eq_or_lt with rfl | hgt
          · simp [Ψ, show V 0 = u_ray t₀ from μ.extend_zero]
          · simp [Ψ, not_le.mpr hgt]
      have hsh := param_disk_cross_eVariationOn_shift (fun s => coordinateToEuclidean (F (V s)))
        t₀ t₀ (t₀ + T₁)
      rw [sub_self, add_sub_cancel_left] at hsh
      exact hc.trans hsh
    have hchain : ENNReal.ofReal (min (((M : ℝ) - 1) * ρ) (Rf - 2 * ρ)) ≤
        ENNReal.ofReal R + eVariationOn (fun s => coordinateToEuclidean (F (V s))) (Icc 0 1) := by
      have hmin_le : min (((M : ℝ) - 1) * ρ) (Rf - 2 * ρ) ≤
          min (((M : ℝ) - 1) * ρ) (Rf - ‖coordinateToEuclidean (F (φ (ρ, θ₀)))‖) :=
        min_le_min le_rfl (by linarith)
      calc ENNReal.ofReal (min (((M : ℝ) - 1) * ρ) (Rf - 2 * ρ))
          ≤ eVariationOn (fun s => coordinateToEuclidean (F (Ψ s))) (Icc 0 (t₀ + T₁)) :=
            (ENNReal.ofReal_le_ofReal hmin_le).trans hII36
        _ = eVariationOn (fun s => coordinateToEuclidean (F (u_ray s))) (Icc 0 t₀) +
            eVariationOn (fun s => coordinateToEuclidean (F (V s))) (Icc 0 T₁) := by
            rw [← hsplit, hp1, hp2]
        _ ≤ ENNReal.ofReal R + eVariationOn (fun s => coordinateToEuclidean (F (V s))) (Icc 0 1) :=
            add_le_add hray_var (eVariationOn.mono _ (Icc_subset_Icc_right hT₁_mem.1.2))
    rw [hLV]
    have hsub_eq : min (((M : ℝ) - 1) * ρ - R) (Rf - (2 * ρ + R)) =
        min (((M : ℝ) - 1) * ρ) (Rf - 2 * ρ) - R := by
      rw [show Rf - (2 * ρ + R) = (Rf - 2 * ρ) - R by ring, min_sub_sub_right]
    rw [hsub_eq]
    exact param_disk_cross_ofReal_sub_le (ht₀.le.trans ht₀R) hchain
  -- Split on which piece of `C_big` we hit at `T₁`!
  rcases param_disk_cross_mem_loop.mp hT₁_mem.2 with hσL | ⟨x, ⟨hx1, hx2⟩, hxeq⟩ | hσR | hαLR
  · exact (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (min_le_left _ _))).trans
      (hExit_II36 (Or.inl (Or.inl hσL)))
  · -- Exited through `φ (ρ, x.2)`: split on `q ∈ Near` vs `q ∉ Near`!
    by_cases hqNear : q ∈ Near
    · have hx1_eq : x.1 = ρ := mem_singleton_iff.mp hx1
      have hθ₁_dom : x.2 ∈ Icc (-Real.pi) ((2 * (m₀ : ℝ) - 1) * Real.pi) :=
        ⟨(H.thetaDom low hL1).1.trans hx2.1, hx2.2.trans (H.thetaDom hR0' high).2⟩
      -- Reparametrize `V` on `[T₁, 1]` as a `Path (φ (ρ, x.2)) q`!
      let rem : Path (φ (ρ, x.2)) q :=
        { toFun := fun s => V (T₁ + (s : ℝ) * (1 - T₁))
          continuous_toFun := hV_cont.comp (continuous_const.add
            (continuous_subtype_val.mul continuous_const))
          source' := by simp [← hxeq, ← hx1_eq]
          target' := by simp [show V 1 = q from μ.extend_one] }
      have hrem_disk : ∀ s, rem s ∈ closedBall (0 : ℂ) 1 := fun s => by
        have hsI : T₁ + (s : ℝ) * (1 - T₁) ∈ Icc (0 : ℝ) 1 :=
          ⟨by nlinarith [s.2.1, hT₁_pos, hT₁_mem.1.2], by nlinarith [s.2.2, hT₁_pos, hT₁_mem.1.2]⟩
        change V (T₁ + (s : ℝ) * (1 - T₁)) ∈ closedBall (0 : ℂ) 1
        rw [hV_val _ hsI]; exact hμ_disk _
      have hrec := cm1_crosscut_circle_near_distance continuousF harmonic₁ hm₀ H.strip nearSub
        connNear nearSlab H.etaAngle H.etaConn H.etaStart H.etaEnd H.etaSphere H.etaSub H.etaNear
        H.inner H.outer hθ₁_dom hqNear rem hrem_disk
      have hrem_le : eVariationOn (fun τ => coordinateToEuclidean (F (rem τ))) univ ≤
          eVariationOn (fun τ => coordinateToEuclidean (F (μ τ))) univ := by
        rw [hLV, param_disk_cross_path_eVariationOn rem (fun w => coordinateToEuclidean (F w))]
        have hcongr : ∀ s ∈ Icc (0 : ℝ) 1,
            coordinateToEuclidean (F (rem.extend s)) =
            coordinateToEuclidean (F (V (T₁ + s * (1 - T₁)))) := fun s hs => by
          rw [Path.extend_extends' rem ⟨s, hs⟩]; rfl
        rw [param_disk_cross_eVariationOn_congr hcongr]
        have hcomp := eVariationOn.comp_eq_of_monotoneOn
          (fun τ => coordinateToEuclidean (F (V τ)))
          (t := Icc (0 : ℝ) 1) (fun s => T₁ + s * (1 - T₁))
          (fun a _ b _ hab => by nlinarith [hT₁_mem.1.2])
        have himg : (fun s : ℝ => T₁ + s * (1 - T₁)) '' Icc 0 1 ⊆ Icc 0 1 := by
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨by nlinarith [hs.1, hT₁_pos, hT₁_mem.1.2], by nlinarith [hs.2, hT₁_mem.1.2]⟩
        change eVariationOn ((fun τ => coordinateToEuclidean (F (V τ))) ∘ fun s => T₁ + s * (1 - T₁))
          (Icc 0 1) ≤ _
        rw [hcomp]
        exact eVariationOn.mono _ himg
      exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hrec.trans hrem_le)
    · -- `q ∉ Near`: direct far-boundary bound `Rf - (2 * ρ + R)`!
      have hfar := farBound q hqS hqNear
      have hed := eVariationOn.edist_le (fun τ => coordinateToEuclidean (F (μ τ)))
        (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval))
      rw [Path.source, Path.target, edist_dist] at hed
      have htri := norm_sub_norm_le (coordinateToEuclidean (F q)) (coordinateToEuclidean (F (u_ray t₀)))
      rw [← dist_eq_norm, dist_comm] at htri
      exact (ENNReal.ofReal_le_ofReal
        (((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith))).trans hed
  · exact (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (min_le_left _ _))).trans
      (hExit_II36 (Or.inl (Or.inr hσR)))
  · exact (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (min_le_left _ _))).trans
      (hExit_II36 (Or.inr hαLR))

/-! ## 5. Unconditional CM I Corollary II.1.23 on a crosscut region of `barrierRegularLocus Q` -/

private theorem cm1_f6_corII123_on_openDisk_aux
    {N : TopologicalSpace.Opens ℂ} (hN : N = cm1OpenDisk 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {lam : ℂ → ℝ} (hlam_sm : ContDiffOn ℝ ∞ lam (ball (0 : ℂ) 1))
    (hlam_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < lam z)
    (hconf : ∀ (x : N) (v w : ℂ), g.inner x v w = (lam x.1) ^ 2 * inner ℝ v w)
    (hnonpos : ∀ (x : N) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {Y : N → Fin 3 → ℝ}
    (hY_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hY_iso : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w) =
          g.inner x v w)
    {F : ℂ → Fin 3 → ℝ} (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hFY : ∀ x : N, F x.1 = Y x)
    {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} {θη : ℝ} {K Near : Set ℂ}
    {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α : ℤ → ℤ → Set ℂ}
    (H : param_disk_cross_setting F φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α)
    (nearSub : Near ⊆ sphere (0 : ℂ) 1)
    (nearLow : ∀ w ∈ Near, F w 0 ≤ 3 * ρ / 4)
    {Rf : ℝ} (farBound : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖coordinateToEuclidean (F w)‖)
    {iL iR kM kP : ℤ} {M : ℕ} (hM : 2 ≤ M) (low : 0 ≤ iL) (gap₁ : iL + M ≤ kM)
    (order : kM ≤ kP) (gap₂ : kP + M ≤ iR) (high : iR ≤ (m₀ : ℤ) - 1)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) N} (curve : AlmostFlatNormalCurve g ν)
    {a b L R : ℝ} (hab : a < b) (ha0 : a < 0) (hLb : L < b) (_hL0 : 0 ≤ L) (hR0 : 0 < R)
    (hγ_inj : InjOn (fun s => ((ν s).proj : ℂ)) (Icc a b))
    (hγ_img : (fun s => ((ν s).proj : ℂ)) '' Ioo a b =
      φ '' ({ρ} ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
    (hγ_sub : (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆
      φ '' ({ρ} ×ˢ Icc (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
    (hγ_mid : ∀ s ∈ Icc 0 L, ∃ θ ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP),
      ((ν s).proj : ℂ) = φ (ρ, θ))
    (hcurv_pos : ∀ s ∈ Ioo a b, 0 < almostFlatGeodesicCurvature Y ν s)
    (hball : ∀ s ∈ Icc 0 L, ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * ρ)
    (hpos_inW : ∀ s ∈ Icc 0 L, ∃ δ > (0 : ℝ), ∀ t ∈ Ioo 0 δ,
      t • (ν s).snd ∈ Exponential.expDomain g (ν s).proj ∧
      (Exponential.expMap g (ν s).proj (t • (ν s).snd)).1 ∈
        param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    (hneg_outside : ∀ s ∈ Ioo a b, ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (-δ) 0,
      t • (ν s).snd ∈ Exponential.expDomain g (ν s).proj ∧
      (Exponential.expMap g (ν s).proj (t • (ν s).snd)).1 ∈
        param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α iL iR))
    (hR_M : R < ((M : ℝ) - 2) * ρ)
    (hR_Rf : 2 * ρ + R < Rf) :
    ∀ s₀ ∈ Icc 0 L, ∀ t ∈ Icc 0 R,
      t • (ν s₀).snd ∈ Exponential.expDomain g (ν s₀).proj ∧
      (0 < t → (Exponential.expMap g (ν s₀).proj (t • (ν s₀).snd)).1 ∈
        param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α iL iR)) ∧
      eVariationOn (fun τ => coordinateToEuclidean
        (F (Exponential.expMap g (ν s₀).proj (τ • (ν s₀).snd)).1)) (Icc 0 t) ≤ ENNReal.ofReal t := by
  subst hN
  exact cm1_crosscut_inD_and_stayW g hlam_sm hlam_pos hconf hnonpos hY_sm hY_iso hF_cont hFY H
    nearSub nearLow farBound hM low gap₁ order gap₂ high curve hab ha0 hLb _hL0 hR0 hγ_inj hγ_img
    hγ_sub hγ_mid hcurv_pos hball hpos_inW hneg_outside hR_M hR_Rf

/-- **Uniform unconditional CM I Corollary II.1.23 on a crosscut region of a regular F6 barrier disk**:
the constants `(m₁, Ω₁)` depend ONLY on `(ω₀, ε)` and are uniform over all `(δ, U, Q, ...)`. -/
theorem cm1_f6_corII123_on_crosscut_region_uniform
    {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∃ Ω₁ : ℝ, 0 < m₁ ∧ 12 < Ω₁ ∧
      ∀ {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ)
        (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
        (_ : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
          ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
        {q : C(closedDisk, U)} {γU : freeLoop U}
        (_ : IsMorreyDisk (canonicalPositiveDomainMetric
          (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
        {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
        (_ : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
        (_ : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
        (_ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
        {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} (_ : 1 ≤ m₀) {θη : ℝ} {K Near : Set ℂ}
        {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α_arc : ℤ → ℤ → Set ℂ}
        (_ : param_disk_cross_setting (fun w => surfaceCartesianEquiv (Q w : 𝔼))
          φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α_arc)
        (_ : Near ⊆ sphere (0 : ℂ) 1) (_ : IsPreconnected Near)
        {a_slab Rf : ℝ}
        (_ : ∀ w ∈ Near, |surfaceCartesianEquiv (Q w : 𝔼) 0| ≤ a_slab)
        (_ : a_slab < ρ / 4)
        (_ : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖(Q w : 𝔼)‖)
        {iL iR kM kP : ℤ} {M : ℕ} (_ : 2 ≤ M) (_ : 0 ≤ iL) (_ : iL + M ≤ kM)
        (_ : kM ≤ kP) (_ : kP + M ≤ iR) (_ : iR ≤ (m₀ : ℤ) - 1)
        {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (barrierRegularLocus Q)}
        (_ : AlmostFlatNormalCurve (barrierRegularMetric hQ) ν)
        {a b : ℝ} (_ : a < b) (_ : a < 0) (_ : 32 * Real.pi * (m₁ : ℝ) * ρ < b)
        (_ : InjOn (fun s => ((ν s).proj : ℂ)) (Icc a b))
        (_ : (fun s => ((ν s).proj : ℂ)) '' Ioo a b =
          φ '' ({ρ} ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
        (_ : (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆
          φ '' ({ρ} ×ˢ Icc (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
          ∃ θ ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP), ((ν s).proj : ℂ) = φ (ρ, θ))
        (_ : ∀ s ∈ Ioo a b, 0 < almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
          1 / (2 * ρ) ≤ almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ∧
            almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ≤ 2 / ρ)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
          ‖coordinateToEuclidean (regularLocusCartesian Q (ν s).proj)‖ ≤ 2 * ρ)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ), ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀,
          t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
          (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
            param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α_arc iL iR))
        (_ : ∀ s ∈ Ioo a b, ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo (-δ₀) 0,
          t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
          (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
            param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α_arc iL iR))
        (_ : Ω₁ ^ 2 * ω₀ * ρ + ρ < ((M : ℝ) - 2) * ρ)
        (_ : 3 * ρ + Ω₁ ^ 2 * ω₀ * ρ < Rf),
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → barrierRegularLocus Q)
            (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph (regularLocusCartesian Q)
            (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ u
            (Ω₁ * ρ / 2) (2 * ω₀ * Ω₁ * ρ) α 2 (ε / 2) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * ρ / 2) (2 * ω₀ * Ω₁ * ρ) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * ρ) (Ω₁ ^ 2 * ω₀ * ρ),
              Ψ w = almostFlatFermiMap (barrierRegularMetric hQ) ν z) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * ρ / 2) (2 * ω₀ * Ω₁ * ρ) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * ρ) (Ω₁ ^ 2 * ω₀ * ρ),
              Ψ w = almostFlatFermiMap (barrierRegularMetric hQ) ν z ∧ z.re < 2 * Ω₁ * ρ ∧
              riemannianEDistOf (barrierRegularMetric hQ) (ν z.im).proj (Ψ w) <
                ENNReal.ofReal (2 * Ω₁ * ρ) ∧
              ∀ t ∈ Icc 0 z.re,
                t • (ν z.im).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν z.im).proj ∧
                (0 < t → (Exponential.expMap (barrierRegularMetric hQ) (ν z.im).proj
                  (t • (ν z.im).snd)).1 ∈
                  param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α_arc iL iR)) ∧
                eVariationOn (fun τ => coordinateToEuclidean (surfaceCartesianEquiv
                  (Q (Exponential.expMap (barrierRegularMetric hQ) (ν z.im).proj
                    (τ • (ν z.im).snd)).1 : 𝔼))) (Icc 0 t) ≤ ENNReal.ofReal t := by
  obtain ⟨m₁, Ω₁, hm₁, hΩ12, hcor⟩ := cm1_corII123_of_outward_rays_quarter.{0} hω hε
  refine ⟨m₁, Ω₁, hm₁, hΩ12, ?_⟩
  intro δ hδ U hU flat q γU hq Q hQ hReg core harmonic φ r₂ R₂ ρ m₀ hm₀ θη K Near e σ z θ' α_arc
    H nearSub connNear a_slab Rf nearSlab ha_slab farBound iL iR kM kP M hM low gap₁ order gap₂
    high ν curve a b hab ha0 hLb hγ_inj hγ_img hγ_sub hγ_mid hcurv_pos hcurv hball
    hpos_inW hneg_outside hRM hRRf
  have ρpos : 0 < ρ := by linarith [H.inner, H.strip.pos]
  have hΩpos : 0 < Ω₁ := by linarith
  have hωpos : 0 < ω₀ := by linarith
  have hm₁R : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  set L : ℝ := 32 * Real.pi * (m₁ : ℝ) * ρ
  set R : ℝ := Ω₁ ^ 2 * ω₀ * ρ
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  let cm1CCLocCompact : LocallyCompactSpace (barrierRegularLocus Q) :=
    (barrierRegularLocus Q).isOpen.locallyCompactSpace
  let cm1CCSigmaCompact : SigmaCompactSpace (barrierRegularLocus Q) := inferInstance
  let cm1CCPreconn : PreconnectedSpace (barrierRegularLocus Q) :=
    isPreconnected_iff_preconnectedSpace.mp (hReg ▸ (convex_ball (0 : ℂ) 1).isPreconnected)
  obtain ⟨smooth, isometric, reg, minimal, nonpos, stable⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic
      (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  obtain ⟨lam, hlam_sm, hlam_pos, hconf⟩ :=
    cm1_barrier_metric_conformal_factor hδ U hU hq hQ hReg harmonic
  let F : ℂ → Fin 3 → ℝ := fun w => surfaceCartesianEquiv (Q w : 𝔼)
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    have ⟨_, O, _, subO, smoothQ⟩ := hQ
    exact surfaceCartesianEquiv.continuous.comp_continuousOn
      (((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO)
  have hharm₁ : ∀ w ∈ ball (0 : ℂ) 1, HarmonicAt (fun x => F x 0) w := fun w hw =>
    ((harmonic w hw).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  have hfarF : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖coordinateToEuclidean (F w)‖ := fun w hwS hwN => by
    rw [show coordinateToEuclidean (F w) = (Q w : 𝔼) from surfaceEuclidean_toCartesian _]
    exact farBound w hwS hwN
  have hnearLow : ∀ w ∈ Near, F w 0 ≤ 3 * ρ / 4 := fun w hw =>
    ((le_abs_self _).trans (nearSlab w hw)).trans (by linarith)
  have hOpenEq : barrierRegularLocus Q = cm1OpenDisk 1 := TopologicalSpace.Opens.ext hReg
  have hstay := cm1_f6_corII123_on_openDisk_aux hOpenEq (barrierRegularMetric hQ) hlam_sm hlam_pos
    hconf nonpos smooth isometric hF_cont (fun _ => rfl) H nearSub hnearLow hfarF hM low gap₁ order
    gap₂ high curve hab ha0 hLb hLpos.le hRpos hγ_inj hγ_img hγ_sub hγ_mid hcurv_pos hball
    hpos_inW hneg_outside (by linarith [hRM, ρpos]) (by linarith [hRRf, ρpos])
  have hinD : ∀ t ∈ Icc 0 R, ∀ s ∈ Icc 0 L,
      polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain (barrierRegularMetric hQ) ν := fun t ht s hs => by
    rw [almost_flat_fermi_chart_mem_domain_iff]; exact (hstay s hs t ht).1
  have hsmallBall : ∀ w ∈ almostFlatStrip L R,
      IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ)
        (almostFlatFermiMap (barrierRegularMetric hQ) ν w) x ≤ ENNReal.ofReal (ρ / 4)} := by
    intro w hw
    have ht_pos : 0 < w.re := hw.1
    have ht_leR : w.re ≤ R := hw.2.1.le
    have hs_mem : w.im ∈ Icc 0 L := ⟨hw.2.2.1.le, hw.2.2.2.le⟩
    obtain ⟨θ₀, hθ₀_mid, hγs_eq⟩ := hγ_mid w.im hs_mem
    let u_ray : ℝ → ℂ := fun τ =>
      (Exponential.expMap (barrierRegularMetric hQ) (ν w.im).proj (τ • (ν w.im).snd)).1
    have hray_cont : ContinuousOn u_ray (Icc 0 w.re) := by
      intro τ hτ
      have hz : polarParameterCLM (τ, w.im) ∈ almostFlatFermiChartDomain (barrierRegularMetric hQ) ν :=
        hinD τ ⟨hτ.1, hτ.2.trans ht_leR⟩ w.im hs_mem
      have hsm := almost_flat_fermi_chart_ray_smooth (barrierRegularMetric hQ) curve.smooth hz
      exact (continuous_subtype_val.continuousAt.comp hsm.continuousAt).continuousWithinAt
    have hray_disk : MapsTo u_ray (Icc 0 w.re) (closedBall (0 : ℂ) 1) := fun τ _ =>
      ball_subset_closedBall (barrierRegularLocus_inside Q
        (Exponential.expMap (barrierRegularMetric hQ) (ν w.im).proj (τ • (ν w.im).snd)).2)
    have hray0 : u_ray 0 = φ (ρ, θ₀) := by
      have hz : (0 : ℝ) • (ν w.im).snd = (0 : TangentSpace 𝓘(ℝ,ℂ) (ν w.im).proj) := zero_smul ℝ _
      change (Exponential.expMap (barrierRegularMetric hQ) (ν w.im).proj ((0 : ℝ) • (ν w.im).snd)).1 = _
      rw [hz, Exponential.expMap_zero]; exact hγs_eq
    have hray_inW : ∀ τ ∈ Ioc 0 w.re,
        u_ray τ ∈ param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α_arc iL iR) := fun τ hτ =>
      (hstay w.im hs_mem τ ⟨hτ.1.le, hτ.2.trans ht_leR⟩).2.1 hτ.1
    have hray_var : eVariationOn (fun τ => coordinateToEuclidean (F (u_ray τ))) (Icc 0 w.re) ≤
        ENNReal.ofReal R :=
      (hstay w.im hs_mem w.re ⟨ht_pos.le, ht_leR⟩).2.2.trans (ENNReal.ofReal_le_ofReal ht_leR)
    set D : ℝ := min (((M : ℝ) - 1) * ρ - R)
      (min (Rf - (2 * ρ + R)) (min (ρ / 2) (min (ρ / 2 - a_slab) (7 * ρ / 12 - a_slab))))
    have h2RD : 2 * (ρ / 8) < D := by
      dsimp only [D]
      refine lt_min (by linarith [hRM, ρpos]) (lt_min (by linarith [hRRf, ρpos])
        (lt_min (by linarith [ρpos]) (lt_min (by linarith [ha_slab, ρpos]) (by linarith [ha_slab, ρpos]))))
    have hp_eq : (almostFlatFermiMap (barrierRegularMetric hQ) ν w).1 = u_ray w.re := by
      have h2 : almostFlatFermiMap (barrierRegularMetric hQ) ν w =
          Exponential.expMap (barrierRegularMetric hQ) (ν w.im).proj (w.re • (ν w.im).snd) := by
        conv_lhs => rw [← almost_flat_fermi_chart_parameter_eq w]
        exact almost_flat_fermi_chart_map_apply (barrierRegularMetric hQ) ν w.re w.im
      exact congrArg Subtype.val h2
    have hcomp := spacer_compact_intrinsic_ball_of_boundary_distance hQ hReg
      (almostFlatFermiMap (barrierRegularMetric hQ) ν w) (R := ρ / 8) (D := D) (by positivity) h2RD
      (fun b_pt μ hbS hμDisk => by
        let μ' : Path (u_ray w.re) b_pt := μ.cast hp_eq rfl
        have hbd := cm1_crosscut_strip_boundary_distance hF_cont hharm₁ hm₀ H nearSub connNear
          nearSlab (by linarith) hfarF (by omega : 1 ≤ M) low gap₁ order gap₂ high hθ₀_mid
          (by rw [← hγs_eq]; exact hball w.im hs_mem) ht_pos ht_leR hray_cont hray_disk hray0
          hray_inW hray_var hbS μ' (fun τ => hμDisk τ)
        exact hbd)
    simpa only [show 2 * (ρ / 8) = ρ / 4 by ring] using hcomp
  obtain ⟨T, Ψ, u, α, hmg, hstrip, w_sh, hw_sh, z_sh, hz_sh, hΨ_sh, hre_sh, hdist_sh⟩ :=
    hcor (barrierRegularMetric hQ) smooth isometric reg minimal nonpos stable curve ρpos
      hcurv hball hinD hsmallBall
  refine ⟨T, Ψ, u, α, hmg, hstrip, w_sh, hw_sh, z_sh, hz_sh, hΨ_sh, hre_sh, hdist_sh, fun t ht => ?_⟩
  exact hstay z_sh.im ⟨hz_sh.2.2.1.le, hz_sh.2.2.2.le⟩ t ⟨ht.1, ht.2.trans hz_sh.2.1.le⟩

/-- Compatibility wrapper specializing `cm1_f6_corII123_on_crosscut_region_uniform` to a fixed `(δ, U)`. -/
theorem cm1_f6_corII123_on_crosscut_region
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∃ Ω₁ : ℝ, 0 < m₁ ∧ 12 < Ω₁ ∧
      ∀ (_ : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δ x = 1 →
          ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δ (x + w))
        {q : C(closedDisk, U)} {γU : freeLoop U}
        (_ : IsMorreyDisk (canonicalPositiveDomainMetric
          (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
        {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
        (_ : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
        (_ : ∀ z ∈ closedBall (0 : ℂ) 1, δ (Q z) = 1)
        (_ : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
        {φ : ℝ × ℝ → ℂ} {r₂ R₂ ρ : ℝ} {m₀ : ℕ} (_ : 1 ≤ m₀) {θη : ℝ} {K Near : Set ℂ}
        {e : ℂ} {σ : ℤ → Set ℂ} {z : ℤ → ℂ} {θ' : ℤ → ℝ} {α_arc : ℤ → ℤ → Set ℂ}
        (_ : param_disk_cross_setting (fun w => surfaceCartesianEquiv (Q w : 𝔼))
          φ r₂ R₂ ρ m₀ θη K Near e σ z θ' α_arc)
        (_ : Near ⊆ sphere (0 : ℂ) 1) (_ : IsPreconnected Near)
        {a_slab Rf : ℝ}
        (_ : ∀ w ∈ Near, |surfaceCartesianEquiv (Q w : 𝔼) 0| ≤ a_slab)
        (_ : a_slab < ρ / 4)
        (_ : ∀ w ∈ sphere (0 : ℂ) 1, w ∉ Near → Rf ≤ ‖(Q w : 𝔼)‖)
        {iL iR kM kP : ℤ} {M : ℕ} (_ : 2 ≤ M) (_ : 0 ≤ iL) (_ : iL + M ≤ kM)
        (_ : kM ≤ kP) (_ : kP + M ≤ iR) (_ : iR ≤ (m₀ : ℤ) - 1)
        {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) (barrierRegularLocus Q)}
        (_ : AlmostFlatNormalCurve (barrierRegularMetric hQ) ν)
        {a b : ℝ} (_ : a < b) (_ : a < 0) (_ : 32 * Real.pi * (m₁ : ℝ) * ρ < b)
        (_ : InjOn (fun s => ((ν s).proj : ℂ)) (Icc a b))
        (_ : (fun s => ((ν s).proj : ℂ)) '' Ioo a b =
          φ '' ({ρ} ×ˢ Ioo (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
        (_ : (fun s => ((ν s).proj : ℂ)) '' Icc a b ⊆
          φ '' ({ρ} ×ˢ Icc (2 * Real.pi * iL + Real.pi) (2 * Real.pi * iR - Real.pi)))
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
          ∃ θ ∈ Icc (2 * Real.pi * kM) (2 * Real.pi * kP), ((ν s).proj : ℂ) = φ (ρ, θ))
        (_ : ∀ s ∈ Ioo a b, 0 < almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
          1 / (2 * ρ) ≤ almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ∧
            almostFlatGeodesicCurvature (regularLocusCartesian Q) ν s ≤ 2 / ρ)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ),
          ‖coordinateToEuclidean (regularLocusCartesian Q (ν s).proj)‖ ≤ 2 * ρ)
        (_ : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * ρ), ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀,
          t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
          (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
            param_disk_minp_inside (param_disk_cross_loop φ ρ σ θ' α_arc iL iR))
        (_ : ∀ s ∈ Ioo a b, ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo (-δ₀) 0,
          t • (ν s).snd ∈ Exponential.expDomain (barrierRegularMetric hQ) (ν s).proj ∧
          (Exponential.expMap (barrierRegularMetric hQ) (ν s).proj (t • (ν s).snd)).1 ∈
            param_disk_minp_outside (param_disk_cross_loop φ ρ σ θ' α_arc iL iR))
        (_ : Ω₁ ^ 2 * ω₀ * ρ + ρ < ((M : ℝ) - 2) * ρ)
        (_ : 3 * ρ + Ω₁ ^ 2 * ω₀ * ρ < Rf),
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → barrierRegularLocus Q)
            (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph (regularLocusCartesian Q)
            (surfaceCurvatureScale (regularLocusCartesian Q)) T Ψ u
            (Ω₁ * ρ / 2) (2 * ω₀ * Ω₁ * ρ) α 2 (ε / 2) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * ρ / 2) (2 * ω₀ * Ω₁ * ρ) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * ρ) (Ω₁ ^ 2 * ω₀ * ρ),
              Ψ w = almostFlatFermiMap (barrierRegularMetric hQ) ν z) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * ρ / 2) (2 * ω₀ * Ω₁ * ρ) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * ρ) (Ω₁ ^ 2 * ω₀ * ρ),
              Ψ w = almostFlatFermiMap (barrierRegularMetric hQ) ν z ∧ z.re < 2 * Ω₁ * ρ ∧
              riemannianEDistOf (barrierRegularMetric hQ) (ν z.im).proj (Ψ w) <
                ENNReal.ofReal (2 * Ω₁ * ρ) := by
  obtain ⟨m₁, Ω₁, hm₁, hΩ12, h⟩ := cm1_f6_corII123_on_crosscut_region_uniform hω hε
  refine ⟨m₁, Ω₁, hm₁, hΩ12, fun flat q γU hq Q hQ hReg core harmonic φ r₂ R₂ ρ m₀ hm₀ θη K Near e σ z θ' α_arc H nearSub connNear a_slab Rf nearSlab ha_slab farBound iL iR kM kP M hM low gap₁ order gap₂ high ν curve a b hab ha0 hLb hγ_inj hγ_img hγ_sub hγ_mid hcurv_pos hcurv hball hpos_inW hneg_outside hRM hRRf => ?_⟩
  obtain ⟨T, Ψ, u, α, hmg, hstrip, w_sh, hw_sh, z_sh, hz_sh, hΨ_sh, hre_sh, hdist_sh, _⟩ :=
    h hδ U hU flat hq hQ hReg core harmonic hm₀ H nearSub connNear nearSlab ha_slab farBound hM low gap₁ order gap₂ high curve hab ha0 hLb hγ_inj hγ_img hγ_sub hγ_mid hcurv_pos hcurv hball hpos_inW hneg_outside hRM hRRf
  exact ⟨T, Ψ, u, α, hmg, hstrip, w_sh, hw_sh, z_sh, hz_sh, hΨ_sh, hre_sh, hdist_sh⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_expMap_mem_expDomain_of_agree_on_openDisk
#print axioms TwoAxisHelicoid.cm1_unit_speed_geodesic_eVariationOn_le
#print axioms TwoAxisHelicoid.cm1_crosscut_inD_and_stayW
#print axioms TwoAxisHelicoid.cm1_crosscut_strip_boundary_distance
#print axioms TwoAxisHelicoid.cm1_f6_corII123_on_crosscut_region_uniform
#print axioms TwoAxisHelicoid.cm1_f6_corII123_on_crosscut_region
