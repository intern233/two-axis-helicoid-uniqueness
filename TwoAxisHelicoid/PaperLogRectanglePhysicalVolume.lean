import TwoAxisHelicoid.PaperActualLogMultigraphAreaLower
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex MeasureTheory Manifold
open scoped ENNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

theorem log_rectangle_volume (a b c d:ℝ) :
    volume {z:ℂ|a<z.re ∧ z.re<b ∧ c<z.im ∧ z.im<d}=
      ENNReal.ofReal (b-a)*ENNReal.ofReal (d-c) := by
  let S:Set (ℝ×ℝ):=Ioo a b ×ˢ Ioo c d
  have eq:{z:ℂ|a<z.re ∧ z.re<b ∧ c<z.im ∧ z.im<d}=measurableEquivRealProd ⁻¹' S:=by
    ext z
    change (a<z.re ∧ z.re<b ∧ c<z.im ∧ z.im<d) ↔ (a<z.re ∧ z.re<b) ∧ c<z.im ∧ z.im<d
    tauto
  rw [eq,volume_preserving_equiv_real_prod.measure_preimage (isOpen_Ioo.prod isOpen_Ioo).measurableSet.nullMeasurableSet]
  change (volume.prod volume) (Ioo a b ×ˢ Ioo c d)=_
  rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]

theorem normalized_modelHaar_area_factor (U:Set ℂ) (v:ℝ) :
    ENNReal.ofReal (v/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))*(modelHaar (E:=ℂ)) U=
      ENNReal.ofReal v * volume U := by
  let h:=Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume
  have hp:0<(h:ℝ):=by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E:=ℂ)) volume
  have eq:(modelHaar (E:=ℂ)) U=(h:ℝ≥0∞)*volume U:=congrArg (fun m:Measure ℂ=>m U) (Measure.isAddLeftInvariant_eq_smul (modelHaar (E:=ℂ)) volume)
  rw [eq,←mul_assoc]
  congr 1
  change ENNReal.ofReal (v/(h:ℝ))*(h:ℝ≥0∞)=_
  rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul' hp.le,div_mul_cancel₀ _ hp.ne']

/-- Area of all turns in one original multigraph, with its actual horizontal
scale and the unnormalized Lebesgue area of the logarithmic rectangle. -/
theorem true_multigraph_area_on_log_rectangle
    {s:PaperSurface} {a:ℝ} (ap:0<a) {p:s.carrier}
    {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {φ:ℂ→s.carrier} {u:ℂ→ℝ}
    {ρ t α:ℝ} {N:ℕ} {ε:ℝ}
    (g:AlmostFlatMultigraph (fun q=>a • s.position q-a • s.position p)
      (surfaceCurvatureScale (fun q=>a • s.position q)) T φ u ρ t α N ε)
    (inj:InjOn φ (almostFlatLogRegion ρ t α N))
    {c:ℝ} (cp:0<c) (ρp:0<ρ) (inner₀:ρ≤c) (outer:2*c≤t):
    let U:=almostFlatLogRegion c (2*c) α N
    ENNReal.ofReal (c^2*Real.log 2*(2*Real.pi*N))≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea (φ '' U) := by
  intro U
  have sub:U⊆almostFlatLogRegion ρ t α N:=by
    intro z hz
    exact ⟨(Real.log_le_log ρp inner₀).trans_lt hz.1,hz.2.1.trans_le (Real.log_le_log (by positivity) outer),hz.2.2⟩
  have lev:=actual_logarithmic_multigraph_area_lower ap g inj (isOpen_almostFlatLogRegion c (2*c) α N) sub cp (fun z hz=>by
    rw [←Real.exp_log cp]
    exact Real.exp_le_exp.mpr hz.1.le)
  have size:volume U=ENNReal.ofReal (Real.log 2)*ENNReal.ofReal (2*Real.pi*N):=by
    rw [show volume U=_ from log_rectangle_volume (Real.log c) (Real.log (2*c)) α (α+2*Real.pi*N)]
    rw [Real.log_mul (by norm_num) cp.ne',add_sub_cancel_right,add_sub_cancel_left]
  rw [normalized_modelHaar_area_factor,size,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))] at lev
  exact lev
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_multigraph_area_on_log_rectangle
