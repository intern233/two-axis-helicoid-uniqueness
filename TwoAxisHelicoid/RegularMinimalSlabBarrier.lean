import TwoAxisHelicoid.MinimalQuadraticSlabBarrier
import TwoAxisHelicoid.MinimalManifoldComplexStructure
import TwoAxisHelicoid.CurvatureScaleDilation

namespace TwoAxisHelicoid
open Complex Matrix Filter Set Topology
open scoped Topology ContDiff

/-- The thin-slab barrier is independent of any assumed conformal
coordinates: the necessary harmonic chart is constructed from the
actual regular minimal immersion. -/
theorem regular_minimal_quadratic_slab_no_minimum {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ 2 X z) (regular : Function.Injective (fderiv ℝ X z))
    (minimal : ∀ᶠ w in 𝓝 z, coordinateMeanCurvature X w=0)
    {V : Fin 3 → ℝ} (unit : V ⬝ᵥ V=1)
    (thin : 9*(V ⬝ᵥ X z)^2<X z ⬝ᵥ X z) :
    ¬IsLocalMin (fun w => quadraticSlabBarrier V (X w)) z := by
  intro minimum
  obtain ⟨k,inside,_,_,metric,harmonic,_⟩ :=
    regular_minimal_chart_actual_complex_data smooth regular minimal
  obtain ⟨c,positive,factor⟩ := metric.self_of_nhds
  obtain ⟨equal,orth,injective⟩ := conformal_immersion_of_metric_factor _ positive factor
  have conformal : ConformalCoordinateDerivatives (X ∘ k.symm) (k z) :=
    (conformalCoordinateDerivatives_iff_dot (harmonic.1.differentiableAt (by norm_num))).mpr ⟨equal,orth⟩
  have small : 9*(V ⬝ᵥ (X ∘ k.symm) (k z))^2<
      (X ∘ k.symm) (k z) ⬝ᵥ (X ∘ k.symm) (k z) := by
    simpa only [Function.comp_apply,k.left_inv inside] using thin
  apply minimal_quadratic_slab_no_local_minimum harmonic conformal injective unit small
  change ∀ᶠ w in 𝓝 (k z), quadraticSlabBarrier V (X (k.symm (k z)))≤
    quadraticSlabBarrier V (X (k.symm w))
  rw [k.left_inv inside]
  exact (k.tendsto_symm inside).eventually minimum

/-- Actual smooth minimal surfaces satisfy the same barrier maximum
principle at every point, including after translating the center. -/
theorem minimal_surface_quadratic_slab_no_minimum {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {p : M} {V c : Fin 3 → ℝ} (unit : V ⬝ᵥ V=1)
    (thin : 9*(V ⬝ᵥ (Y p-c))^2<(Y p-c) ⬝ᵥ (Y p-c)) :
    ¬IsLocalMin (fun q => quadraticSlabBarrier V (Y q-c)) p := by
  intro minimum
  let e := chartAt ℂ p
  have source : p∈e.source := mem_chart_source ℂ p
  have target : e p∈e.target := e.map_source source
  let X := fun z => Y (e.symm z)-c
  have data := regular p (e p) target
  have smooth : ContDiffAt ℝ 2 X (e p) :=
    (data.1.of_le (by norm_num)).sub contDiffAt_const
  have injective : Function.Injective (fderiv ℝ X (e p)) := by
    have d := (data.1.differentiableAt (by simp)).hasFDerivAt.sub_const c
    change Function.Injective (fderiv ℝ (fun z => (Y ∘ e.symm) z-c) (e p))
    rw [d.fderiv]
    exact data.2
  have zero : ∀ᶠ w in 𝓝 (e p), coordinateMeanCurvature X w=0 := by
    filter_upwards [e.open_target.mem_nhds target] with w hw
    have h := minimal_surface_chart_meanCurvature_zero regular minimal (regular p) hw
    simpa only [one_smul,X,e,Function.comp_apply] using coordinate_minimal_dilation_translation
      (a:=1) one_ne_zero c h
  have small : 9*(V ⬝ᵥ X (e p))^2<X (e p) ⬝ᵥ X (e p) := by
    simpa only [X,e.left_inv source] using thin
  apply regular_minimal_quadratic_slab_no_minimum smooth injective zero unit small
  change ∀ᶠ w in 𝓝 (e p), quadraticSlabBarrier V (Y (e.symm (e p))-c)≤
    quadraticSlabBarrier V (Y (e.symm w)-c)
  rw [e.left_inv source]
  exact (e.tendsto_symm source).eventually minimum

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regular_minimal_quadratic_slab_no_minimum
#print axioms TwoAxisHelicoid.minimal_surface_quadratic_slab_no_minimum
