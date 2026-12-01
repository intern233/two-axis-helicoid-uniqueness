import TwoAxisHelicoid.CatenoidMinimalMaximum
import TwoAxisHelicoid.RegularMinimalSlabBarrier

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- The catenoid comparison maximum principle applies in arbitrary
regular C² minimal parameters; its conformal chart is constructed. -/
theorem regular_minimal_catenoid_parameter_extremum {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ 2 X z) (regular : Function.Injective (fderiv ℝ X z))
    (minimal : ∀ᶠ w in 𝓝 z, coordinateMeanCurvature X w=0)
    (inside : X z∈CatenoidThinCone)
    (extremum : IsLocalMin (catenoidLeafScale ∘ X) z ∨ IsLocalMax (catenoidLeafScale ∘ X) z) :
    ∀ᶠ w in 𝓝 z, catenoidLeafScale (X w)=catenoidLeafScale (X z) := by
  obtain ⟨k,source,_,_,metric,harmonic,_⟩ :=
    regular_minimal_chart_actual_complex_data smooth regular minimal
  let Y := X ∘ k.symm
  have data : ∀ᶠ w in 𝓝 (k z),
      ((∀ j, HarmonicAt (fun u => Y u j) w) ∧ ConformalCoordinateDerivatives Y w) ∧
        Function.Injective (fderiv ℝ Y w) := by
    filter_upwards [harmonic.eventually,metric] with w hw hm
    obtain ⟨c,positive,factor⟩ := hm
    obtain ⟨equal,orth,injective⟩ := conformal_immersion_of_metric_factor _ positive factor
    exact ⟨⟨fun j => hw.comp_CLM (ContinuousLinearMap.proj j),
      (conformalCoordinateDerivatives_iff_dot (hw.1.differentiableAt (by norm_num))).mpr
        ⟨equal,orth⟩⟩,injective⟩
  have cone : Y (k z)∈CatenoidThinCone := by
    simpa only [Y,Function.comp_apply,k.left_inv source] using inside
  have ex : IsLocalMin (catenoidLeafScale ∘ Y) (k z) ∨ IsLocalMax (catenoidLeafScale ∘ Y) (k z) := by
    rcases extremum with lo | hi
    · left
      change ∀ᶠ w in 𝓝 (k z), catenoidLeafScale (X (k.symm (k z)))≤catenoidLeafScale (X (k.symm w))
      rw [k.left_inv source]
      exact (k.tendsto_symm source).eventually lo
    · right
      change ∀ᶠ w in 𝓝 (k z), catenoidLeafScale (X (k.symm w))≤catenoidLeafScale (X (k.symm (k z)))
      rw [k.left_inv source]
      exact (k.tendsto_symm source).eventually hi
  have constant := minimal_surface_catenoid_parameter_no_nontrivial_extremum
    (data.mono fun _ h => h.1) data.self_of_nhds.2 cone ex
  filter_upwards [(k.continuousAt source).eventually constant,k.open_source.mem_nhds source] with w hw win
  simpa only [Y,Function.comp_apply,k.left_inv win,k.left_inv source] using hw

/-- The same comparison holds on the original smooth minimal manifold
after an arbitrary translation of the catenoid center. -/
theorem minimal_manifold_catenoid_parameter_extremum {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {p : M} {c : Fin 3 → ℝ} (inside : Y p-c∈CatenoidThinCone)
    (extremum : IsLocalMin (fun q => catenoidLeafScale (Y q-c)) p ∨
      IsLocalMax (fun q => catenoidLeafScale (Y q-c)) p) :
    ∀ᶠ q in 𝓝 p, catenoidLeafScale (Y q-c)=catenoidLeafScale (Y p-c) := by
  let e := chartAt ℂ p
  have source : p∈e.source := mem_chart_source ℂ p
  have target : e p∈e.target := e.map_source source
  let X := fun z => Y (e.symm z)-c
  have data := regular p (e p) target
  have smooth : ContDiffAt ℝ 2 X (e p) := (data.1.of_le (by norm_num)).sub contDiffAt_const
  have derivative := (data.1.differentiableAt (by simp)).hasFDerivAt.sub_const c
  have injective : Function.Injective (fderiv ℝ X (e p)) := by
    change Function.Injective (fderiv ℝ (fun z => (Y ∘ e.symm) z-c) (e p))
    rw [derivative.fderiv]
    exact data.2
  have zero : ∀ᶠ w in 𝓝 (e p), coordinateMeanCurvature X w=0 := by
    filter_upwards [e.open_target.mem_nhds target] with w hw
    have h := minimal_surface_chart_meanCurvature_zero regular minimal (regular p) hw
    simpa only [one_smul,X,e,Function.comp_apply] using coordinate_minimal_dilation_translation
      (a:=1) one_ne_zero c h
  have cone : X (e p)∈CatenoidThinCone := by simpa only [X,e.left_inv source] using inside
  have ex : IsLocalMin (catenoidLeafScale ∘ X) (e p) ∨ IsLocalMax (catenoidLeafScale ∘ X) (e p) := by
    rcases extremum with lo | hi
    · left
      change ∀ᶠ w in 𝓝 (e p), catenoidLeafScale (Y (e.symm (e p))-c)≤catenoidLeafScale (Y (e.symm w)-c)
      rw [e.left_inv source]
      exact (e.tendsto_symm source).eventually lo
    · right
      change ∀ᶠ w in 𝓝 (e p), catenoidLeafScale (Y (e.symm w)-c)≤catenoidLeafScale (Y (e.symm (e p))-c)
      rw [e.left_inv source]
      exact (e.tendsto_symm source).eventually hi
  have constant := regular_minimal_catenoid_parameter_extremum smooth injective zero cone ex
  filter_upwards [(e.continuousAt source).eventually constant,e.open_source.mem_nhds source] with q hq qin
  simpa only [X,e.left_inv qin,e.left_inv source] using hq

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_manifold_catenoid_parameter_extremum
