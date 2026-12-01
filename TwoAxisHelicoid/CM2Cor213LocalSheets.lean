import TwoAxisHelicoid.CM2Lemma215AssemblyCore
import TwoAxisHelicoid.SheetDichotomy
import TwoAxisHelicoid.SurfaceSheetSeparation

/-!
# CM II Corollary 2.13 & Proposition 4.15: intrinsic sheet membership and Harnack step

* `cm2_intrinsic_ball_on_sheet`: intrinsic ball `B_δ(p)` (`0 < δ ≤ r`) lies in `G.parameter '' ball 0 δ`.
* `cm2_sheet_harnack_step`: Harnack propagation step over `B_{r / 72}(p₁)` for disjoint `ρ`-close `r`-sheets.
* `cm2_uniformTangentGraph_riemannianEDist_tight`: tight intrinsic distance `≤ (11 / 10) * ‖a‖` when `200 B r ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Cor213LocalSheets

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Intrinsic balls lie on curvature-scale sheets -/

/-- **Intrinsic balls lie on curvature-scale sheets**: every point `q` at intrinsic distance `< δ`
from `p` (`0 < δ < r`) lies in `G.parameter '' ball 0 δ`. -/
theorem cm2_intrinsic_ball_on_sheet
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace} {p : M} {B r δ : ℝ}
    (G : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1)
    (hδ : 0 < δ) (hδr : δ ≤ r)
    {q : M} (hq : riemannianEDistOf g p q < ENNReal.ofReal δ) :
    q ∈ G.parameter '' ball (0 : normalReferencePlane (N p)) δ := by
  let cm2SheetBallRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hq
  have hlen : riemannianCurveELength g γ 0 1 < ENNReal.ofReal δ := by
    rwa [riemannianCurveELength_eq_pathELength]
  let X := coordinateToEuclidean ∘ Y
  have hXsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ X :=
    coordinateToEuclidean.contDiff.contMDiff.comp smoothY
  -- Bound `‖X (γ t) - X p‖ < δ` for all `t ∈ Icc 0 1`
  have hXdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖X (γ t) - X p‖ < δ := by
    intro t ht
    have hXγC1 : ContDiffOn ℝ 1 (X ∘ γ) (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (hXsm.of_le (by simp)).comp_contMDiffOn hγC1
    have hcontDeriv : ContinuousOn (fun s => derivWithin (X ∘ γ) (Icc 0 1) s) (Icc 0 1) := by
      have hf := hXγC1.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
      exact (hf.clm_apply continuousOn_const).congr fun s _ => rfl
    have hftc : X (γ t) - X (γ 0) = ∫ s in (0 : ℝ)..t, derivWithin (X ∘ γ) (Icc 0 1) s := by
      have hderiv : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt (X ∘ γ) (derivWithin (X ∘ γ) (Icc 0 1) s) s := by
        intro s hs
        have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)
        have hdiff : DifferentiableAt ℝ (X ∘ γ) s :=
          (hXγC1.differentiableOn (by simp)).differentiableAt hmem
        simpa only [derivWithin_of_mem_nhds hmem] using hdiff.hasDerivAt
      have hint : IntervalIntegrable (fun s => derivWithin (X ∘ γ) (Icc 0 1) s) volume 0 t :=
        (hcontDeriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hXγC1.continuousOn.mono (Icc_subset_Icc_right ht.2)) hderiv hint).symm
    have hnormInt : ‖X (γ t) - X p‖ ≤ ∫ s in (0 : ℝ)..1, ‖derivWithin (X ∘ γ) (Icc 0 1) s‖ := by
      rw [← hγ0, hftc]
      calc ‖∫ s in (0 : ℝ)..t, derivWithin (X ∘ γ) (Icc 0 1) s‖
          ≤ ∫ s in (0 : ℝ)..t, ‖derivWithin (X ∘ γ) (Icc 0 1) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..1, ‖derivWithin (X ∘ γ) (Icc 0 1) s‖ := by
            have hint1 : IntervalIntegrable (fun s => ‖derivWithin (X ∘ γ) (Icc 0 1) s‖) volume 0 t :=
              (hcontDeriv.norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
            have hint2 : IntervalIntegrable (fun s => ‖derivWithin (X ∘ γ) (Icc 0 1) s‖) volume t 1 :=
              (hcontDeriv.norm.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
            have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
            have hnn : 0 ≤ ∫ s in t..1, ‖derivWithin (X ∘ γ) (Icc 0 1) s‖ :=
              intervalIntegral.integral_nonneg ht.2 fun s _ => norm_nonneg _
            linarith
    have hspeedEq : ∀ s ∈ Ioo (0 : ℝ) 1,
        ‖derivWithin (X ∘ γ) (Icc 0 1) s‖ = riemannianCurveSpeed g γ s := by
      intro s hs
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hmdγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s :=
        (hγC1.contMDiffAt hmem).mdifferentiableAt (by simp)
      have hchain := mfderiv_comp s (hXsm.mdifferentiable (by simp) (γ s)) hmdγ
      rw [mfderiv_eq_fderiv] at hchain
      have hval : derivWithin (X ∘ γ) (Icc 0 1) s =
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ s)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s)) := by
        rw [derivWithin_of_mem_nhds hmem]
        exact congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L 1) hchain
      unfold riemannianCurveSpeed
      rw [← isometric (γ s)]
      change ‖derivWithin (X ∘ γ) (Icc 0 1) s‖ = Real.sqrt
        (@inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ s)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ s)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ s (1 : TangentSpace 𝓘(ℝ,ℝ) s))))
      rw [← hval, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hOF : ENNReal.ofReal (∫ s in (0 : ℝ)..1, ‖derivWithin (X ∘ γ) (Icc 0 1) s‖) ≤
        riemannianCurveELength g γ 0 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal hcontDeriv.norm.integrableOn_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ => norm_nonneg _)]
      unfold riemannianCurveELength
      have hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hdiff : (Icc (0 : ℝ) 1 \ Ioo 0 1) = {0, 1} := by
          ext s; simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨⟨h0, h1⟩, hn⟩
            rcases eq_or_lt_of_le h0 with rfl | h0'
            · exact Or.inl rfl
            · rcases eq_or_lt_of_le h1 with rfl | h1'
              · exact Or.inr rfl
              · exact absurd ⟨h0', h1'⟩ hn
          · rintro (rfl | rfl) <;> simp [zero_le_one]
        have hnull : volume (Icc (0 : ℝ) 1 \ Ioo 0 1) = 0 := by
          rw [hdiff]; exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs hsIcc
        by_contra hn; exact hs ⟨hsIcc, hn⟩
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with s hs
      rw [hspeedEq s hs]
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (lt_of_le_of_lt hOF hlen)
    linarith
  -- Clopen argument on `Icc 0 1`
  let K := normalReferencePlane (N p)
  let P := K.orthogonalProjectionOnto
  let Gδ := G.restrict hδr
  let W : Set M := Gδ.parameter '' ball (0 : K) δ
  have Wopen : IsOpen W := Gδ.parameter_image_isOpen embedded regular unit
  let α : ℝ → K := fun t => P (X (γ t) - X p)
  have hγCont : ContinuousOn γ (Icc 0 1) := hγC1.continuousOn
  have αcont : ContinuousOn α (Icc 0 1) :=
    P.continuous.comp_continuousOn
      ((coordinateToEuclidean.continuous.comp_continuousOn
        (embedded.continuous.comp_continuousOn hγCont)).sub continuousOn_const)
  have αball : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ ball (0 : K) δ := fun t ht => by
    rw [mem_ball_zero_iff]
    exact (K.norm_orthogonalProjectionOnto_apply_le _).trans_lt (hXdist t ht)
  let Fz : ℝ → SurfaceEuclideanSpace := fun t => X (G.parameter (α t)) - X (γ t)
  have Fzcont : ContinuousOn Fz (Icc 0 1) :=
    (coordinateToEuclidean.continuous.comp_continuousOn
      (embedded.continuous.comp_continuousOn
        (G.continuous.comp αcont fun t ht => ball_subset_ball hδr (αball t ht)))).sub
      (coordinateToEuclidean.continuous.comp_continuousOn (embedded.continuous.comp_continuousOn hγCont))
  have memW : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W ↔ Fz t = 0 := by
    intro t ht
    constructor
    · rintro ⟨a, ha, hat⟩
      have hα : α t = a := by
        show P (X (γ t) - X p) = a
        rw [← hat]
        exact G.projection a (ball_subset_ball hδr ha)
      show X (G.parameter (α t)) - X (γ t) = 0
      rw [hα]
      change X (Gδ.parameter a) - X (γ t) = 0
      rw [hat, sub_self]
    · intro h0
      have heq : X (G.parameter (α t)) = X (γ t) := sub_eq_zero.mp h0
      have hY : Y (G.parameter (α t)) = Y (γ t) := by
        have h1 := congrArg surfaceCartesianEquiv heq
        dsimp only [X, Function.comp_apply] at h1
        rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at h1
      exact ⟨α t, αball t ht, embedded.injective hY⟩
  let S : Set ℝ := γ ⁻¹' W
  have hsub : Icc (0 : ℝ) 1 ⊆ S := by
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, isPreconnected_Icc⟩
    let uSub : Set (Icc (0 : ℝ) 1) := {x | γ x.1 ∈ W}
    have huSubOpen : IsOpen uSub :=
      Wopen.preimage (continuousOn_iff_continuous_domRestrict.mp hγCont)
    have huSubClosed : IsClosed uSub := by
      have heq : uSub = (fun x : Icc (0 : ℝ) 1 => Fz x.1) ⁻¹' {0} := by
        ext x; exact memW x.1 x.2
      rw [heq]
      exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp Fzcont)
    have hclopen : IsClopen uSub := ⟨huSubClosed, huSubOpen⟩
    have hne : uSub.Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩,
      ⟨0, mem_ball_self hδ, by rw [Gδ.center, hγ0]⟩⟩
    have hall : uSub = univ := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
    intro t ht
    have : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈ uSub := by rw [hall]; trivial
    exact this
  have h1 := hsub (right_mem_Icc.mpr zero_le_one)
  rwa [mem_preimage, hγ1] at h1

/-! ### Harnack sheet propagation step (shared by Corollary 2.13 and Proposition 4.15) -/

/-- **Harnack sheet propagation step**: given two disjoint `ρ`-close `r`-sheets `G₁` at `p₁` and
`G₂` at `p₂` (`200 * B * r ≤ 1`, `60 * ρ ≤ r`), every `q₁` at intrinsic distance `< r / 72` from
`p₁` has a matching point `q₂ ∈ G₂.parameter '' ball 0 r` with:
* `‖Y₂ q₂ - Y₁ q₁‖ ≤ 3 * C_H * ρ`,
* `q₂` on the same side of the tangent plane of `p₁` as the normal hit at `p₁`
  (so `⟪Y₂ q₂ - Y₁ q₁, N₁ p₁⟫` and `⟪Y₂ q₂₀ - Y₁ p₁, N₁ p₁⟫` have the same strict sign),
* and `q₂₀` at `p₁` satisfies `Y₂ q₂₀ = Y₁ p₁ + t₀ • N₁ p₁` with `0 < |t₀| ≤ 3 * ρ`. -/
theorem cm2_sheet_harnack_step
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℝ,ℂ) ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₁)
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace} {p₁ : M₁} {p₂ : M₂}
    {B r ρ : ℝ}
    (G₁ : UniformTangentGraph Y₁ N₁ p₁ B r) (G₂ : UniformTangentGraph Y₂ N₂ p₂ B r)
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (smoothY₁ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₁)
    (isometric₁ : ∀ (q : M₁) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q w⟫ =
        g₁.inner q v w)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    (unit₁ : ‖N₁ p₁‖ = 1) (unit₂ : ‖N₂ p₂‖ = 1) (Bp : 0 ≤ B) (rp : 0 < r)
    (small : 200 * B * r ≤ 1)
    (disjointSheets : ∀ a ∈ ball (0 : normalReferencePlane (N₁ p₁)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r, Y₁ (G₁.parameter a) ≠ Y₂ (G₂.parameter b))
    (hρ : 60 * ρ ≤ r)
    (close : ‖coordinateToEuclidean (Y₂ p₂) - coordinateToEuclidean (Y₁ p₁)‖ ≤ ρ) :
    ∃ σ_side : ℝ, (σ_side = 1 ∨ σ_side = -1) ∧
      (∃ b₀ ∈ ball (0 : normalReferencePlane (N₂ p₂)) r, ∃ t₀ : ℝ,
        0 < σ_side * t₀ ∧ |t₀| ≤ 3 * ρ ∧
        coordinateToEuclidean (Y₂ (G₂.parameter b₀)) =
          coordinateToEuclidean (Y₁ p₁) + t₀ • N₁ p₁) ∧
      (∀ q₁ : M₁, riemannianEDistOf g₁ p₁ q₁ < ENNReal.ofReal (r / 72) →
        ∃ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r, ∃ h : ℝ,
          0 < σ_side * h ∧ |h| ≤ minimalGraphSeparationHarnackConstant * (3 * ρ) ∧
          coordinateToEuclidean (Y₂ (G₂.parameter b)) =
            coordinateToEuclidean (Y₁ q₁) + h • N₁ p₁) := by
  obtain ⟨u₁, u₂, hsheets, h01, h02, hord, hharn⟩ :=
    uniformTangentGraph_sheet_separation G₁ G₂ embedded₁ embedded₂ regular₁ regular₂
      minimal₁ minimal₂ perpendicular₁ perpendicular₂ unit₁ unit₂ Bp rp small disjointSheets
      hρ close
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (r / 6) := mem_ball_self (by positivity)
  obtain ⟨_, ⟨b₀, hb₀, hhit₀⟩, _, _, _, _, _, _⟩ := hsheets 0 h0mem
  have hhit₀' : coordinateToEuclidean (Y₂ (G₂.parameter b₀)) =
      coordinateToEuclidean (Y₁ p₁) + u₂ 0 • N₁ p₁ := by
    simpa only [map_zero, Submodule.coe_zero, add_zero] using hhit₀
  -- Map `q₁` with `dist < r / 72` to `z ∈ ball 0 (r / 72)` via `cm2_intrinsic_ball_on_sheet`
  have hpoint : ∀ q₁ : M₁, riemannianEDistOf g₁ p₁ q₁ < ENNReal.ofReal (r / 72) →
      ∃ z ∈ ball (0 : ℂ) (r / 72), G₁.complexParameter unit₁ z = q₁ := by
    intro q₁ hq₁
    obtain ⟨a, ha, rfl⟩ := cm2_intrinsic_ball_on_sheet g₁ embedded₁ smoothY₁ isometric₁ regular₁
      G₁ unit₁ (by positivity) (by linarith) hq₁
    let z : ℂ := (normalReferencePlaneCoordinates unit₁).symm a
    have hz : z ∈ ball (0 : ℂ) (r / 72) := by
      rw [mem_ball_zero_iff]
      have hnorm : ‖z‖ = ‖a‖ := (normalReferencePlaneCoordinates unit₁).symm.norm_map a
      rw [hnorm]
      exact mem_ball_zero_iff.mp ha
    refine ⟨z, hz, ?_⟩
    show G₁.parameter (normalReferencePlaneCoordinates unit₁ z) = G₁.parameter a
    rw [LinearIsometryEquiv.apply_symm_apply]
  rcases hord with hlt | hgt
  · refine ⟨1, Or.inl rfl, ⟨b₀, hb₀, u₂ 0, ?_, h02, hhit₀'⟩, ?_⟩
    · have := hlt 0 h0mem; linarith
    · intro q₁ hq₁
      obtain ⟨z, hz, rfl⟩ := hpoint q₁ hq₁
      have hz6 : z ∈ ball (0 : ℂ) (r / 6) := ball_subset_ball (by linarith) hz
      obtain ⟨heq₁, ⟨b, hb, heq₂⟩, _, _, _, _, _, _⟩ := hsheets z hz6
      obtain ⟨hsep, _⟩ := hharn z hz
      refine ⟨b, hb, u₂ z - u₁ z, ?_, hsep, ?_⟩
      · have := hlt z hz6; linarith
      · rw [heq₂, heq₁, sub_smul]; abel
  · refine ⟨-1, Or.inr rfl, ⟨b₀, hb₀, u₂ 0, ?_, h02, hhit₀'⟩, ?_⟩
    · have := hgt 0 h0mem; linarith
    · intro q₁ hq₁
      obtain ⟨z, hz, rfl⟩ := hpoint q₁ hq₁
      have hz6 : z ∈ ball (0 : ℂ) (r / 6) := ball_subset_ball (by linarith) hz
      obtain ⟨heq₁, ⟨b, hb, heq₂⟩, _, _, _, _, _, _⟩ := hsheets z hz6
      obtain ⟨hsep, _⟩ := hharn z hz
      refine ⟨b, hb, u₂ z - u₁ z, ?_, hsep, ?_⟩
      · have := hgt z hz6; linarith
      · rw [heq₂, heq₁, sub_smul]; abel

private theorem cm2_uniformTangentGraph_deriv_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace}
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {p : M} {B r : ℝ} (G : UniformTangentGraph Y N p B r)
    (unit : ‖N p‖ = 1) (Bp : 0 ≤ B) (small : 200 * B * r ≤ 1)
    {b a : normalReferencePlane (N p)} (hb : b ∈ ball 0 r) :
    ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) b a‖ ≤ (11 / 10) * ‖a‖ := by
  let K := normalReferencePlane (N p)
  let v : SurfaceEuclideanSpace := fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) b a
  have hprojV : K.orthogonalProjectionOnto v = a := by
    have hprojEv : (fun x : K => K.orthogonalProjectionOnto
        (coordinateToEuclidean (Y (G.parameter x)) - coordinateToEuclidean (Y p))) =ᶠ[𝓝 b] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hb) fun x hxx => G.projection x hxx
    have hd1 := K.orthogonalProjectionOnto.hasFDerivAt.comp b
      (((G.smooth b hb).differentiableAt (by simp)).hasFDerivAt.sub_const
        (coordinateToEuclidean (Y p)))
    have hd2 : HasFDerivAt (fun x : K => K.orthogonalProjectionOnto
        (coordinateToEuclidean (Y (G.parameter x)) - coordinateToEuclidean (Y p)))
        (ContinuousLinearMap.id ℝ K) b :=
      (hasFDerivAt_id b).congr_of_eventuallyEq hprojEv
    have heq := congrArg (fun L : K →L[ℝ] K => L a) (hd1.unique hd2)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using heq
  have hperpV : ⟪v, N (G.parameter b)⟫ = 0 := by
    let q := G.parameter b
    let e := chartAt ℂ q
    have hsrc : q ∈ e.source := mem_chart_source ℂ q
    have hYsm : ContDiffAt ℝ ∞ (Y ∘ G.parameter) b := by
      have heq : Y ∘ G.parameter = surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) := by
        funext x; exact (surfaceCartesian_toEuclidean _).symm
      rw [heq]; exact surfaceCartesianEquiv.contDiff.contDiffAt.comp b (G.smooth b hb)
    have hψ := embedded_surface_parameter_chart_smooth embedded (regular q) hsrc hYsm
    have hcont : ContinuousAt G.parameter b :=
      (G.continuous b hb).continuousAt (isOpen_ball.mem_nhds hb)
    have hfac : ((coordinateToEuclidean ∘ Y) ∘ G.parameter) =ᶠ[𝓝 b]
        (coordinateToEuclidean ∘ (Y ∘ e.symm)) ∘ (e ∘ G.parameter) := by
      filter_upwards [hcont.eventually (e.open_source.mem_nhds hsrc)] with x hxx
      show coordinateToEuclidean (Y (G.parameter x)) = coordinateToEuclidean (Y (e.symm (e (G.parameter x))))
      rw [e.left_inv hxx]
    have hdZ := coordinateToEuclidean.hasFDerivAt.comp (e q)
      (((regular q (e q) (e.map_source hsrc)).1).differentiableAt (by simp)).hasFDerivAt
    have hdψ := (hψ.differentiableAt (by simp)).hasFDerivAt
    have hd := (hdZ.comp b hdψ).congr_of_eventuallyEq hfac
    dsimp only [v]; rw [hd.fderiv]
    exact perpendicular q (fderiv ℝ (e ∘ G.parameter) b a)
  have hpyth : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ⟪v, N p⟫ ^ 2 := by
    have hdecomp : v = (a : SurfaceEuclideanSpace) + ⟪v, N p⟫ • N p := by
      have h1 := normalReferencePlane_projection unit v
      rw [hprojV, fixedNormalProjection_apply, projectedTangentVelocity] at h1
      have h2 := eq_add_of_sub_eq h1.symm
      simpa only [add_comm] using h2
    have horth : ⟪(a : SurfaceEuclideanSpace), N p⟫ = 0 := (normalReferencePlane_mem (N p) a).mp a.2
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, inner_smul_right, horth, norm_smul, unit, mul_one,
      Real.norm_eq_abs, sq_abs, Submodule.norm_coe]
    ring
  have hnormalPart : |⟪v, N p⟫| ≤ (1 / 50) * ‖v‖ := by
    have hrew : ⟪v, N p⟫ = ⟪v, N p - N (G.parameter b)⟫ := by rw [inner_sub_right, hperpV, sub_zero]
    rw [hrew]
    have hcs := abs_real_inner_le_norm v (N p - N (G.parameter b))
    have hnm : ‖N p - N (G.parameter b)‖ ≤ 4 * B * r := by
      rw [norm_sub_rev]
      have h1 := G.normal_change b hb
      have h2 : ‖b‖ ≤ r := (mem_ball_zero_iff.mp hb).le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc |⟪v, N p - N (G.parameter b)⟫| ≤ ‖v‖ * ‖N p - N (G.parameter b)‖ := hcs
      _ ≤ ‖v‖ * (4 * B * r) := mul_le_mul_of_nonneg_left hnm (norm_nonneg _)
      _ ≤ (1 / 50) * ‖v‖ := by nlinarith [norm_nonneg v]
  have hsq : ⟪v, N p⟫ ^ 2 ≤ ((1 / 50) * ‖v‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnormalPart 2
  have hv2 : ‖v‖ ^ 2 ≤ ((11 / 10) * ‖a‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖a‖]
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hv2

/-- **Tight intrinsic distance bound on a small-tilt curvature-scale sheet**: when `200 * B * r ≤ 1`,
the radial curve `t ↦ G.parameter (t • a)` has speed `≤ (11 / 10) * ‖a‖`, so
`riemannianEDistOf g p (G.parameter a) ≤ ENNReal.ofReal ((11 / 10) * ‖a‖)`. -/
theorem cm2_uniformTangentGraph_riemannianEDist_tight
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace}
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {p : M} {B r : ℝ} (G : UniformTangentGraph Y N p B r)
    (unit : ‖N p‖ = 1) (Bp : 0 ≤ B) (small : 200 * B * r ≤ 1)
    {a : normalReferencePlane (N p)} (ha : a ∈ ball 0 r) :
    riemannianEDistOf g p (G.parameter a) ≤ ENNReal.ofReal ((11 / 10) * ‖a‖) := by
  let K := normalReferencePlane (N p)
  let γ : ℝ → M := fun t => G.parameter (t • a)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, t • a ∈ ball (0 : K) r := fun t ht => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    have ha' : ‖a‖ < r := mem_ball_zero_iff.mp ha
    calc t * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a)
      _ = ‖a‖ := one_mul _
      _ < r := ha'
  have hXγ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ γ) t := fun t ht => by
    change ContDiffAt ℝ ∞
      (((coordinateToEuclidean ∘ Y) ∘ G.parameter) ∘ ((ContinuousLinearMap.id ℝ ℝ).smulRight a)) t
    exact (G.smooth (t • a) (hball t ht)).comp t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight a).contDiff.contDiffAt
  have hYγ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Y ∘ γ) t := fun t ht => by
    have heq : Y ∘ γ = surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ γ) := by
      funext s; exact (surfaceCartesian_toEuclidean (Y (γ s))).symm
    rw [heq]
    exact surfaceCartesianEquiv.contDiff.contDiffAt.comp t (hXγ t ht)
  have hγSmoothAt : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ t := fun t ht => by
    have hcont : ContinuousAt γ t :=
      embedded.isInducing.continuousAt_iff.mpr (hYγ t ht).continuousAt
    have hchart : ContDiffAt ℝ ∞ (chartAt ℂ (γ t) ∘ γ) t :=
      embedded_surface_parameter_chart_smooth embedded (regular (γ t))
        (mem_chart_source ℂ (γ t)) (hYγ t ht)
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    simpa only [mfld_simps] using hchart.contDiffWithinAt
  have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1) := fun t ht =>
    ((hγSmoothAt t ht).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffWithinAt
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, riemannianCurveSpeed g γ t ≤ (11 / 10) * ‖a‖ := by
    intro t ht
    have hb := hball t ht
    have physical : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
      coordinateToEuclidean.contDiff.contMDiff.comp smoothY
    have hchain := mfderiv_comp t (physical.mdifferentiable (by simp) (γ t))
      ((hγSmoothAt t ht).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hchain
    have hval : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)) :=
      congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L 1) hchain
    let v : SurfaceEuclideanSpace := fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) (t • a) a
    have hfd : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ γ) t 1 = v := by
      have hline : HasFDerivAt (fun s : ℝ => s • a) ((ContinuousLinearMap.id ℝ ℝ).smulRight a) t :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight a).hasFDerivAt
      have hcomp := ((G.smooth (t • a) hb).differentiableAt (by simp)).hasFDerivAt.comp t hline
      change fderiv ℝ (((coordinateToEuclidean ∘ Y) ∘ G.parameter) ∘ (fun s : ℝ => s • a)) t 1 = v
      rw [hcomp.fderiv]
      simp [v]
    have hvBound : ‖v‖ ≤ (11 / 10) * ‖a‖ :=
      cm2_uniformTangentGraph_deriv_bound embedded regular perpendicular G unit Bp small hb
    unfold riemannianCurveSpeed
    rw [← isometric (γ t)]
    have hinner :
        @inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t))) = ‖v‖ ^ 2 := by
      rw [← hval, hfd, real_inner_self_eq_norm_sq]
    change Real.sqrt
        (@inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))) ≤ (11 / 10) * ‖a‖
    rw [hinner, Real.sqrt_sq (norm_nonneg v)]
    exact hvBound
  have hlen := riemannianCurveELength_le g (C := ⟨(11 / 10) * ‖a‖, by positivity⟩) hspeed
  let cm2TightRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist 𝓘(ℝ,ℂ) p (G.parameter a) ≤ _
  have hstart : γ 0 = p := by simp only [γ, zero_smul, G.center]
  have hfinish : γ 1 = G.parameter a := by simp only [γ, one_smul]
  have hdist := riemannianEDist_le_pathELength hγC1 hstart hfinish zero_le_one
  rw [← riemannianCurveELength_eq_pathELength] at hdist
  refine hdist.trans (hlen.trans ?_)
  rw [sub_zero, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_coe_nnreal (p := ⟨(11 / 10) * ‖a‖, by positivity⟩)]
  exact le_rfl

end CM2Cor213LocalSheets
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_intrinsic_ball_on_sheet
#print axioms TwoAxisHelicoid.cm2_sheet_harnack_step
#print axioms TwoAxisHelicoid.cm2_uniformTangentGraph_riemannianEDist_tight
