import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding

/-!
# Section 8 Full Homology-Level Spin Quadratic Form on Arbitrary Open Planar Domains (`U : Opens ℂ`)

For EVERY open subset `U : Opens ℂ` of the complex plane (genus-0 open surfaces: disks, annuli,
multiply punctured planes), constructs the intrinsic singular-`H₁` spin quadratic form
`openPlaneSpinQuadratic U E μ hμ : geometricSingularH1 U ⟶ spinCoefficient`, proving
Lemma `8.2(2)` (vanishing intersection pairing) and Definition `8.1(4)` (agreement with
`surfaceCurveSpinValue` on every regular `C¹` embedded closed curve in `U`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle CategoryTheory AlgebraicTopology Convexity
open scoped Topology ContDiff Manifold Bundle BigOperators

section OpenPlaneSpin

private theorem openPlane_chart_symm_val (U : TopologicalSpace.Opens ℂ) (u : U) {w : ℂ}
    (hw : w ∈ (chartAt ℂ u).target) : ((chartAt ℂ u).symm w).1 = w :=
  (chartAt ℂ u).right_inv hw

/-- Global `dz`-evaluation function for a smooth spin structure on ANY open planar domain
`U : Opens ℂ` (disks, annuli, multiply punctured planes, etc.). -/
def openPlaneFlatSquare (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (v : Bundle.TotalSpace ℂ E) : ℂ :=
  (show ℂ →L[ℂ] ℂ from (μ v).2) (1 : ℂ)

private theorem openPlaneFlatSquare_continuous (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) :
    Continuous (openPlaneFlatSquare U E μ) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  let u₀ := v₀.1
  let k₀ := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := U)) u₀
  have hμ_triv : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => (k₀ (μ v)).2 1) v₀ := by
    have h := ((FiberBundle.continuousAt_totalSpace (ℂ →L[ℂ] ℂ) _).mp
      (hμ.2.2.2.continuous.continuousAt (x := v₀))).2
    have hb : (μ v₀).1 = u₀ := hμ.1 v₀
    exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.continuousAt).comp
      (by simpa only [k₀, hb] using h)
  have hsrc : ∀ᶠ v : Bundle.TotalSpace ℂ E in 𝓝 v₀, v.1 ∈ (chartAt ℂ u₀).source :=
    (FiberBundle.continuous_proj ℂ E).continuousAt
      ((chartAt ℂ u₀).open_source.mem_nhds (mem_chart_source ℂ u₀))
  refine hμ_triv.congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with v hv
  have hμv : μ v = ⟨v.1, (μ v).2⟩ := Bundle.TotalSpace.ext (hμ.1 v) (heq_of_eq rfl)
  rw [hμv]
  have ht1 : (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) u₀ ⟨v.1, (1 : ℂ)⟩).2 = 1 := by
    change (tangentBundleCore 𝓘(ℂ) U).coordChange (achart ℂ v.1) (achart ℂ u₀) v.1 1 = 1
    simp only [tangentBundleCore, achart_def, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
    have hev : ((chartAt ℂ u₀) ∘ (chartAt ℂ v.1).symm) =ᶠ[𝓝 (chartAt ℂ v.1 v.1)] id := by
      have htg := (chartAt ℂ v.1).open_target.mem_nhds ((chartAt ℂ v.1).map_source (mem_chart_source ℂ v.1))
      filter_upwards [htg] with w hw
      change ((chartAt ℂ v.1).symm w).1 = w
      exact openPlane_chart_symm_val U v.1 hw
    rw [hev.fderiv_eq, fderiv_id]; rfl
  have hpair := cotangent_tangent_triv_apply hv (μ v).2 (1 : ℂ)
  rw [ht1] at hpair
  exact hpair.symm

private theorem openPlaneFlatSquare_hom (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (u : U) (a : ℂ) (v : E u) :
    openPlaneFlatSquare U E μ ⟨u, a • v⟩ = a ^ 2 * openPlaneFlatSquare U E μ ⟨u, v⟩ := by
  unfold openPlaneFlatSquare
  rw [hμ.2.1 u a v]
  rfl

private theorem openPlaneFlatSquare_surj (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (u : U) :
    Function.Surjective (fun v : E u => openPlaneFlatSquare U E μ ⟨u, v⟩) := by
  intro c
  obtain ⟨w, hw⟩ := hμ.2.2.1 ⟨u, c • ContinuousLinearMap.id ℂ ℂ⟩
  have hb : w.1 = u := (hμ.1 w).symm.trans (congrArg Bundle.TotalSpace.proj hw)
  cases w with
  | mk b v =>
    dsimp only at hb; subst b
    refine ⟨v, ?_⟩
    have hfib := congrArg (fun p : SurfaceCotangentTotal (Y := U) => (show ℂ →L[ℂ] ℂ from p.2)) hw
    exact (congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hfib).trans (by simp)

/-- **Intrinsic singular-`H₁` spin quadratic form** on **EVERY** open planar domain `U : Opens ℂ`
(genus-0 open surfaces: disks, annuli, multiply punctured planes), with vanishing intersection
pairing (`q_S(c₁ + c₂) = q_S(c₁) + q_S(c₂)`). -/
def openPlaneSpinQuadratic (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) :
    geometricSingularH1 U ⟶ spinCoefficient :=
  doubleCoverMonodromyH1
    (quadraticLineRootProjection E (openPlaneFlatSquare U E μ))
    (quadraticLineRootProjection_isCoveringMap E _
      (openPlaneFlatSquare_continuous U E μ hμ)
      (openPlaneFlatSquare_hom U E μ hμ)
      (openPlaneFlatSquare_surj U E μ hμ))
    (quadraticLineRootProjection_surjective E _ (openPlaneFlatSquare_surj U E μ hμ))
    (quadraticLineRootDeck_free E _ (openPlaneFlatSquare_hom U E μ hμ))
    (quadraticLineRootProjection_fibers E _
      (openPlaneFlatSquare_hom U E μ hμ) (openPlaneFlatSquare_surj U E μ hμ))

/-- **Lemma 8.2(2) (EVERY Open Planar Domain `U : Opens ℂ`)**: `q_S(c₁ + c₂) = q_S(c₁) + q_S(c₂)`
(intersection form vanishes on planar domains). -/
theorem paper_lemma_8_2_part_2_open_plane (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (c₁ c₂ : geometricSingularH1 U) :
    openPlaneSpinQuadratic U E μ hμ (c₁ + c₂) =
      openPlaneSpinQuadratic U E μ hμ c₁ + openPlaneSpinQuadratic U E μ hμ c₂ :=
  map_add (openPlaneSpinQuadratic U E μ hμ).hom c₁ c₂

/-- **Definition 8.1(4) (EVERY Open Planar Domain `U : Opens ℂ`)**: for EVERY regular `C¹`
embedded closed curve `u` in `U`, `openPlaneSpinQuadratic U E μ hμ [u] = surfaceCurveSpinValue E μ hμ u`. -/
theorem paper_definition_8_1_part_4_open_plane (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    openPlaneSpinQuadratic U E μ hμ (geometricCircleHomologyClass u) =
      surfaceCurveSpinValue E μ hμ u smooth regular := by
  let γ : ℝ → ℂ := fun t => (u (t : OrientationCircle)).1
  have hγ : ContDiff ℝ 1 γ := by
    have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 γ :=
      ((openSubsetRealInclusion U).contMDiff.of_le (by simp)).comp smooth
    exact contMDiff_iff_contDiff.mp hsm
  have hper : Function.Periodic γ 1 := fun t => by
    change (u ((t + 1 : ℝ) : OrientationCircle)).1 = (u (t : OrientationCircle)).1
    congr 2; exact QuotientAddGroup.eq.mpr (by simp [AddSubgroup.mem_zmultiples])
  have hvel (t : ℝ) : deriv γ t = surfaceCurveVelocity u t := rfl
  have hγ_reg (t : ℝ) : deriv γ t ≠ 0 := hvel t ▸ regular t
  have hsimple : ∀ t h : ℝ, h ∈ Ioo (0 : ℝ) 1 → γ (t + h) ≠ γ t := by
    intro t h hh heq
    have hu : u ((t + h : ℝ) : OrientationCircle) = u (t : OrientationCircle) := Subtype.ext heq
    have hcircle := embedded.injective hu
    have hmem : (h : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have hsub := QuotientAddGroup.eq.mp hcircle
      simpa [sub_eq_add_neg, add_assoc] using hsub
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hnr : (n : ℝ) = h := by simpa using hn
    have h0n : (0 : ℤ) < n := by exact_mod_cast (hnr.symm ▸ hh.1 : (0 : ℝ) < (n : ℝ))
    have hn1 : n < (1 : ℤ) := by exact_mod_cast (hnr.symm ▸ hh.2 : (n : ℝ) < 1)
    omega
  let Q := openPlaneFlatSquare U E μ
  have hQ_cont := openPlaneFlatSquare_continuous U E μ hμ
  have hQ_hom := openPlaneFlatSquare_hom U E μ hμ
  have hQ_surj := openPlaneFlatSquare_surj U E μ hμ
  have hcov := quadraticLineRootProjection_isCoveringMap E Q hQ_cont hQ_hom hQ_surj
  obtain ⟨r₀, hr₀⟩ := quadraticLineRootProjection_surjective E Q hQ_surj (u 0)
  let F : C(unitInterval, QuadraticLineRoots E Q) :=
    hcov.liftPath (geometricOrientationCircleLoop u) r₀ hr₀.symm
  have hF_proj : ∀ s : unitInterval, quadraticLineRootProjection E Q (F s) = u (s.1 : OrientationCircle) :=
    fun s => congrFun (hcov.liftPath_lifts (geometricOrientationCircleLoop u) r₀ hr₀.symm) s
  have hχ_val : openPlaneSpinQuadratic U E μ hμ (geometricCircleHomologyClass u) =
      doubleCoverFiberDiff (F 1) (F 0) :=
    doubleCoverMonodromyH1_circle _ hcov (quadraticLineRootProjection_surjective E Q hQ_surj)
      (quadraticLineRootDeck_free E Q hQ_hom)
      (quadraticLineRootProjection_fibers E Q hQ_hom hQ_surj) u F hF_proj
  let m : ZMod 2 := doubleCoverFiberDiff (F 1) (F 0)
  let k : ℕ := m.val
  let α : C(unitInterval, ℂ) :=
    ⟨fun s => Complex.exp (-((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
  let β : C(unitInterval, ℂ) :=
    ⟨fun s => Complex.exp (((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I), by fun_prop⟩
  have hv_flat_cont : Continuous (fun s : unitInterval =>
      (⟨u (s.1 : OrientationCircle), (1 : ℂ)⟩ : TangentBundle 𝓘(ℂ) U)) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [FiberBundle.continuousAt_totalSpace]
    have hbase : ContinuousAt (fun s : unitInterval => u (s.1 : OrientationCircle)) s₀ :=
      smooth.continuous.continuousAt.comp continuous_subtype_val.continuousAt
    refine ⟨hbase, ?_⟩
    let u₀ := u (s₀.1 : OrientationCircle)
    have hsrc : ∀ᶠ s in 𝓝 s₀, u (s.1 : OrientationCircle) ∈ (chartAt ℂ u₀).source :=
      hbase ((chartAt ℂ u₀).open_source.mem_nhds (mem_chart_source ℂ u₀))
    refine (continuousAt_const (y := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with s _
    change (tangentBundleCore 𝓘(ℂ) U).coordChange (achart ℂ (u (s.1 : OrientationCircle))) (achart ℂ u₀) _ 1 = (1 : ℂ)
    simp only [tangentBundleCore, achart_def, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id, fderivWithin_univ]
    have hev : ((chartAt ℂ u₀) ∘ (chartAt ℂ (u (s.1 : OrientationCircle))).symm) =ᶠ[
        𝓝 (chartAt ℂ (u (s.1 : OrientationCircle)) (u (s.1 : OrientationCircle)))] id := by
      have htg := (chartAt ℂ (u (s.1 : OrientationCircle))).open_target.mem_nhds
        ((chartAt ℂ (u (s.1 : OrientationCircle))).map_source (mem_chart_source ℂ _))
      filter_upwards [htg] with w hw
      change ((chartAt ℂ (u (s.1 : OrientationCircle))).symm w).1 = w
      exact openPlane_chart_symm_val U (u (s.1 : OrientationCircle)) hw
    rw [hev.fderiv_eq, fderiv_id]; rfl
  let v_flat : C(unitInterval, TangentBundle 𝓘(ℂ) U) := ⟨_, hv_flat_cont⟩
  let v_tw : C(unitInterval, TangentBundle 𝓘(ℂ) U) :=
    ⟨fun s => ⟨u (s.1 : OrientationCircle), α s * (1 : ℂ)⟩,
      complex_smul_tangentBundle_continuous α v_flat⟩
  have hv_tw_ne (s : unitInterval) : (show ℂ from (v_tw s).2) ≠ 0 := by
    change α s * 1 ≠ 0
    rw [mul_one]
    exact Complex.exp_ne_zero _
  have hα0 : α 0 = 1 := by simp [α]
  have hα1 : α 1 = 1 := by
    change Complex.exp (-((2 * Real.pi * (k : ℝ) * 1 : ℝ) : ℂ) * I) = 1
    rw [mul_one, neg_mul, Complex.exp_neg,
      show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  have h01 : ((1 : unitInterval).1 : OrientationCircle) = ((0 : unitInterval).1 : OrientationCircle) := by
    change ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle)
    simp [AddCircle.coe_period]
  have hv_tw_closed : v_tw 1 = v_tw 0 := by
    refine Bundle.TotalSpace.ext (congrArg u h01) (heq_of_eq ?_)
    change α 1 * 1 = α 0 * 1
    rw [hα1, hα0]
  let g : C(unitInterval, Bundle.TotalSpace ℂ E) :=
    ⟨fun s => complexLineScale E (β s, (F s).1),
      (complexLineScale_continuous E).comp
        (β.continuous.prodMk (continuous_subtype_val.comp F.continuous))⟩
  have hβsq_α (s : unitInterval) : β s ^ 2 * α s = 1 := by
    change Complex.exp (((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I) ^ 2 *
      Complex.exp (-((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I) = 1
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : ((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I +
        ((Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I +
        -((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hg_closed : g 1 = g 0 := by
    have hp01 : quadraticLineRootProjection E Q (F 1) = quadraticLineRootProjection E Q (F 0) := by
      rw [hF_proj 1, hF_proj 0, h01]
    rcases (quadraticLineRootProjection_fibers E Q hQ_hom hQ_surj (F 1) (F 0)).mp hp01 with hEq | hDeck
    · have hm0 : m = 0 := by dsimp only [m]; rw [hEq, doubleCoverFiberDiff_self]
      have hk0 : k = 0 := by dsimp only [k]; rw [hm0]; rfl
      change complexLineScale E (β 1, (F 1).1) = complexLineScale E (β 0, (F 0).1)
      rw [hEq]; simp [β, hk0]
    · have hne : F 1 ≠ F 0 := by rw [hDeck]; exact quadraticLineRootDeck_free E Q hQ_hom (F 0)
      have hm1 : m = 1 := by dsimp only [m, doubleCoverFiberDiff]; classical simp [hne]
      have hk1 : k = 1 := by dsimp only [k]; rw [hm1]; rfl
      have hβ1 : β 1 = -1 := by
        change Complex.exp (((Real.pi * (k : ℝ) * 1 : ℝ) : ℂ) * I) = -1
        rw [hk1]; simp [Complex.exp_pi_mul_I]
      have hβ0 : β 0 = 1 := by simp [β]
      change complexLineScale E (β 1, (F 1).1) = complexLineScale E (β 0, (F 0).1)
      rw [hβ1, hβ0, hDeck]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change (-1 : ℂ) • (-(F 0).1.2) = (1 : ℂ) • (F 0).1.2
      simp
  have hlift : HasSurfaceClosedSpinLift E μ u v_tw := by
    refine ⟨g, fun s => hF_proj s, hg_closed, fun s => ⟨1, zero_lt_one, ?_⟩⟩
    change (show ℂ →L[ℂ] ℂ from (μ ⟨(F s).1.1, β s • (F s).1.2⟩).2) (α s * 1) = 1
    rw [hμ.2.1 (F s).1.1 (β s) (F s).1.2]
    have hlin := map_smul (show ℂ →L[ℂ] ℂ from (μ (F s).1).2) (α s) (1 : ℂ)
    change β s ^ 2 * (show ℂ →L[ℂ] ℂ from (μ (F s).1).2) (α s * 1) = 1
    rw [show α s * (1 : ℂ) = α s • (1 : ℂ) from rfl, hlin, smul_eq_mul]
    have hF1 : (show ℂ →L[ℂ] ℂ from (μ (F s).1).2) 1 = 1 := (F s).2
    rw [hF1, mul_one, hβsq_α s]
  rw [(paper_definition_8_1_part_4_general_surface_curve E μ hμ u smooth regular).2
      v_tw (fun _ => rfl) hv_tw_closed hv_tw_ne hlift, hχ_val]
  let w_tw : C(unitInterval, Circle) :=
    ⟨fun s => Circle.exp (-(2 * Real.pi * (k : ℝ) * s.1)), by fun_prop⟩
  have hw_tw_closed : w_tw 1 = w_tw 0 := by
    apply Circle.ext
    change (Circle.exp (-(2 * Real.pi * (k : ℝ) * 1)) : ℂ) = (Circle.exp (-(2 * Real.pi * (k : ℝ) * 0)) : ℂ)
    simp only [Circle.coe_exp, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.ofReal_neg]
    exact hα1
  have hratio_eq : surfaceCurveTangentRatio u smooth regular v_tw (fun _ => rfl) hv_tw_ne =
      circleLoopQuotient (regularCurveDirection γ hγ hγ_reg) w_tw := by
    ext s
    change (unitComplexDirection (surfaceCurveVelocity u s.1 / (α s * 1))
        (div_ne_zero (regular s.1) (hv_tw_ne s)) : ℂ) =
      ((unitComplexDirection (deriv γ s.1) (hγ_reg s.1) / w_tw s : Circle) : ℂ)
    rw [Circle.coe_div]
    have hdiv : surfaceCurveVelocity u s.1 / (α s * 1) = deriv γ s.1 / (w_tw s : ℂ) := by
      rw [mul_one, ← hvel s.1]
      congr 1
      change Complex.exp (-((2 * Real.pi * (k : ℝ) * s.1 : ℝ) : ℂ) * I) =
        (Circle.exp (-(2 * Real.pi * (k : ℝ) * s.1)) : ℂ)
      rw [Circle.coe_exp, Complex.ofReal_neg]
    simp only [unitComplexDirection, hdiv, norm_div, Circle.norm_coe, div_one]
    exact div_right_comm _ _ _
  have hw_wind : (circleLoopWinding w_tw hw_tw_closed : ZMod 2) = m := by
    let θ : C(unitInterval, ℝ) := ⟨fun s => -(2 * Real.pi * (k : ℝ) * s.1), by fun_prop⟩
    have hθ := circleLoopWinding_eq_lift w_tw hw_tw_closed θ (fun _ => rfl)
    have hw_int : circleLoopWinding w_tw hw_tw_closed = -(k : ℤ) := by
      apply Int.cast_injective (α := ℝ)
      rw [hθ]
      change (-(2 * Real.pi * (k : ℝ) * (1 : unitInterval).1) -
          -(2 * Real.pi * (k : ℝ) * (0 : unitInterval).1)) / (2 * Real.pi) = ((-(k : ℤ) : ℤ) : ℝ)
      rw [Set.Icc.coe_one, Set.Icc.coe_zero]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hpi]; ring
    rw [hw_int, Int.cast_neg, Int.cast_natCast]
    have hkm : (k : ZMod 2) = m := ZMod.natCast_zmod_val m
    rw [hkm]
    rcases zmod_two_cases m with hm | hm <;> rw [hm] <;> decide
  have hperiod : ∀ t, γ (t + 1) = γ t + (0 : ℂ) := fun t => by simp [hper t]
  have hwind_eq : (circleLoopWinding (surfaceCurveTangentRatio u smooth regular v_tw (fun _ => rfl) hv_tw_ne)
        (surfaceCurveTangentRatio_closed u smooth regular v_tw (fun _ => rfl) hv_tw_closed hv_tw_ne) : ZMod 2) =
      (circleLoopWinding (regularCurveDirection γ hγ hγ_reg)
        (regularCurveDirection_closed hγ hperiod hγ_reg) : ZMod 2) + m := by
    have heq : circleLoopWinding (surfaceCurveTangentRatio u smooth regular v_tw (fun _ => rfl) hv_tw_ne)
        (surfaceCurveTangentRatio_closed u smooth regular v_tw (fun _ => rfl) hv_tw_closed hv_tw_ne) =
      circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hγ_reg) w_tw)
        (circleLoopQuotient_closed _ _ (regularCurveDirection_closed hγ hperiod hγ_reg) hw_tw_closed) := by
      have h1 : ∀ (a b : C(unitInterval, Circle)) (ha : a 1 = a 0) (hb : b 1 = b 0),
          a = b → circleLoopWinding a ha = circleLoopWinding b hb := by
        rintro a _ ha hb rfl; rfl
      exact h1 _ _ _ _ hratio_eq
    rw [heq, circleLoopWinding_quotient _ _ (regularCurveDirection_closed hγ hperiod hγ_reg) hw_tw_closed,
      Int.cast_sub, hw_wind]
    have hneg (a : ZMod 2) : -a = a := by rcases zmod_two_cases a with rfl | rfl <;> decide
    rw [sub_eq_add_neg, hneg]
  have hodd := planar_embedded_tangent_winding_odd hγ hper hγ_reg hsimple
  rw [hwind_eq, hodd]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  calc m = m + 0 := (add_zero m).symm
    _ = m + (1 + 1) := by rw [h2]
    _ = 1 + m + 1 := by ring

end OpenPlaneSpin

end TwoAxisHelicoid.Paper
