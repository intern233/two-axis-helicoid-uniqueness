import TwoAxisHelicoid.PaperACompactlySupportedBoundedConformalCutoffHasGlobalSmoothApproximationsWithPrescribedSupportAndPointwiseSlopeError
import TwoAxisHelicoid.PaperAConformalParameterTransfersSharpLocalIntrinsicLipschitzBoundsAndSmoothGradientBoundsInBothDirections
import TwoAxisHelicoid.PaperAContinuousCompactlySupportedMaterialTestInsideOneGenuineChartHasAContinuousZeroExtensionInItsParameterPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Smooth a compact material cutoff supported in one actual conformal chart.
Both the error and the local Lipschitz control are measured in the original
physical surface, and the smooth test remains inside the specified open set. -/
theorem sharp_smooth_approximation_of_a_compact_intrinsic_cutoff_in_one_conformal_chart
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {scale : ℂ → ℝ} (cs : ContinuousOn scale Φ.source) (sp : ∀ z ∈ Φ.source, 0 < scale z)
    (metric : ∀ z ∈ Φ.source, ∀ v : ℂ, let w := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v
      g.inner (Φ z) w w = (scale z)^2 * ‖v‖^2) :
    letI := intrinsicSurfaceMetric g
    ∀ (f B : M → ℝ) (V : Set M), Continuous f → HasCompactSupport f → (∀p,f p∈Icc 0 1) →
      IsOpen V → tsupport f ⊆ V → V ⊆ Φ.target → ContinuousOn B V → (∀p∈V,0≤B p) →
      (∀p∈V,∃ b>0,LipschitzOnWith (Real.toNNReal (B p)) f (ball p b)) →
      ∀ e > 0, ∀ δ > 0, ∃ ψ : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ ⊆ V ∧ (∀p,ψ p∈Icc 0 1 ∧ |ψ p-f p|≤δ) ∧
        ∀p∈V,normGradSqFun (I:=𝓘(ℝ,ℂ)) g ψ p ≤ (B p+e)^2 := by
  let _ := intrinsicSurfaceMetric g
  intro f B V cf ck val vo supp inside cb nn physical e ep δ dp
  obtain ⟨F,cF,kF,sF,eF,vF⟩ := continuous_compact_material_tests_in_a_genuine_chart_pull_back_by_zero_with_controlled_support
    Φ cf ck val (supp.trans inside)
  let W := Φ.source ∩ Φ ⁻¹' V
  have openW : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    inter_mem (Φ.open_source.mem_nhds hz.1) ((Φ.contMDiffOn_toFun.continuousOn.continuousAt
      (Φ.open_source.mem_nhds hz.1)).preimage_mem_nhds (vo.mem_nhds hz.2))
  have inW : tsupport F ⊆ W := by
    intro z hz
    obtain ⟨p,ps,rfl⟩ := sF hz
    have pt := inside (supp ps)
    exact ⟨Φ.symm.map_source' pt,by change Φ (Φ.symm p)∈V; rw [show Φ (Φ.symm p)=p from Φ.right_inv' pt]; exact supp ps⟩
  let B' := B ∘ Φ
  let L z := B' z * scale z
  have sub : W ⊆ Φ.source := inter_subset_left
  have cB : ContinuousOn B' W := cb.comp (Φ.contMDiffOn_toFun.continuousOn.mono sub) fun _ h=>h.2
  have posB (z:ℂ) (hz:z∈W) : 0 ≤ B' z := nn _ hz.2
  have bound (z:ℂ) (hz:z∈W) (ε:ℝ) (pe:0<ε) :
      ∃r>0,LipschitzOnWith (Real.toNNReal (L z+ε)) F (ball z r) := by
    let τ := ε/(B' z+1)
    have denom : 0 < B' z+1 := by linarith [posB z hz]
    have τp : 0 < τ := div_pos pe denom
    obtain ⟨r,rp,_,lip⟩ := conformal_parameter_has_local_intrinsic_lipschitz_constant_arbitrarily_close_to_its_metric_factor g Φ cs sp metric hz.1 τp
    obtain ⟨b,bp,targetLip⟩ := physical _ hz.2
    have ct := Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hz.1)
    obtain ⟨a,ap,close⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem (openW.mem_nhds hz)
      (ball_mem_nhds z rp)) (ct.preimage_mem_nhds (ball_mem_nhds (Φ z) bp)))
    refine ⟨a,ap,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    obtain ⟨⟨xw,xr⟩,xb⟩ := close hx
    obtain ⟨⟨yw,yr⟩,yb⟩ := close hy
    rw [eF (sub xw),eF (sub yw)]
    have h1 := targetLip.dist_le_mul _ xb _ yb
    have h2 := lip.dist_le_mul _ xr _ yr
    have lb := posB z hz
    have ls := sp z hz.1
    change dist (f (Φ x)) (f (Φ y)) ≤ (Real.toNNReal (B' z):ℝ)*dist (Φ x) (Φ y) at h1
    rw [Real.coe_toNNReal _ lb] at h1
    rw [Real.coe_toNNReal _ (add_nonneg ls.le τp.le)] at h2
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg lb ls.le) pe.le)]
    have cost : B' z*τ ≤ ε := by
      dsimp only [τ]
      rw [←mul_div_assoc,div_le_iff₀ denom]
      linarith only [pe,show B' z * ε = ε * B' z by ring,show ε*(B' z+1)=ε*B' z+ε by ring]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 lb).trans (by
      rw [←mul_assoc]; apply mul_le_mul_of_nonneg_right _ dist_nonneg
      change B' z*(scale z+τ) ≤ B' z*scale z+ε
      simpa only [mul_add,add_le_add_iff_left] using (add_le_add_right cost (B' z*scale z))))
  obtain ⟨u,su,ku,uu,values,der⟩ :=
    smooth_a_compactly_supported_unit_cutoff_inside_an_open_window_with_a_prescribed_pointwise_slope_error cF kF vF openW inW
      (cB.mul (cs.mono sub)) ((cs.mono sub).mul continuousOn_const)
      (fun z hz=>mul_nonneg (posB z hz) (sp _ hz.1).le) (fun z hz=>mul_pos (sp _ hz.1) ep) bound dp
  obtain ⟨ψ,sψ,kψ,suppψ,eqψ⟩ := compact_parameter_test_extension Φ su ku (uu.trans sub)
  have actual : tsupport ψ ⊆ V := by rintro _ hp; obtain ⟨z,hz,rfl⟩ := suppψ hp; exact (uu hz).2
  refine ⟨ψ,sψ,kψ,actual,?_,?_⟩
  · intro p
    by_cases hp : p∈V
    · have pt := inside hp
      let z := Φ.symm p
      have zs : z∈Φ.source := Φ.symm.map_source' pt
      have id : Φ z=p := Φ.right_inv' pt
      have a : ψ p=u z := by simpa only [comp_apply,id] using eqψ zs
      have b : F z=f p := by simpa only [comp_apply,id] using eF zs
      rw [a,←b]
      exact values z
    · have pψ := image_eq_zero_of_notMem_tsupport (fun t=>hp (actual t))
      have pf := image_eq_zero_of_notMem_tsupport (fun t=>hp (supp t))
      simp [pψ,pf,dp.le]
  · intro p hp
    have pt := inside hp
    let z := Φ.symm p
    have zs : z∈Φ.source := Φ.symm.map_source' pt
    have id : Φ z=p := Φ.right_inv' pt
    have zw : z∈W := ⟨zs,show Φ z ∈ V from id.symm ▸ hp⟩
    rw [←id]
    apply physical_gradient_square_is_bounded_by_the_square_of_the_coordinate_differential_bound_divided_by_the_true_conformal_factor
      g Φ zs (sp z zs) (metric z zs) sψ
    have same := (eventuallyEq_of_mem (Φ.open_source.mem_nhds zs) eqψ).fderiv_eq (𝕜:=ℝ)
    rw [same]
    exact (der z zw).trans_eq (by dsimp [L,B']; ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sharp_smooth_approximation_of_a_compact_intrinsic_cutoff_in_one_conformal_chart
