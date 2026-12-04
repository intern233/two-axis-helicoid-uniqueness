import TwoAxisHelicoid.PaperPhysicalRayCrossingShellEnergy
import TwoAxisHelicoid.SquareChartGreen
import Mathlib.Analysis.Complex.ReImTopology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric MeasureTheory
open scoped Topology Interval ENNReal ComplexOrder

/-- Integrating the actual first-to-last shell crossing along every
horizontal parameter line gives a lower bound on the conformal area
integral in a compact logarithmic rectangle. -/
theorem rectangle_shell_energy_from_every_ray {X D:ℂ→E3} {l h α β r R H:ℝ}
    (lh:l≤h) (hp:0<H) (length:h-l≤H) (wide:r<R)
    (cx:ContinuousOn X ((Icc l h) ×ℂ (Icc α β)))
    (cd:ContinuousOn D ((Icc l h) ×ℂ (Icc α β))) (md:Measurable D)
    (der:∀y∈Icc α β,∀x∈Icc l h,HasDerivAt (fun t:ℝ=>X ⟨t,y⟩) (D ⟨x,y⟩) x)
    (inside:∀y∈Icc α β,‖X ⟨h,y⟩‖≤r) (outside:∀y∈Icc α β,R≤‖X ⟨l,y⟩‖) :
    ENNReal.ofReal ((R-r)^2/H) * ENNReal.ofReal (β-α) ≤
      ∫⁻z in {z∈((Icc l h) ×ℂ (Icc α β))|‖X z‖∈Icc r R},ENNReal.ofReal (‖D z‖^2) := by
  let Q:=(Icc l h) ×ℂ (Icc α β)
  let B:={z∈Q|‖X z‖∈Icc r R}
  let F:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖D z‖^2)
  let G:=B.indicator F
  have qcl:IsClosed Q:=by exact isClosed_Icc.reProdIm isClosed_Icc
  have bc:IsClosed B:=cx.norm.preimage_isClosed_of_isClosed qcl isClosed_Icc
  have mg:Measurable G:=(ENNReal.measurable_ofReal.comp (md.norm.pow_const 2)).indicator bc.measurableSet
  have mass : (∫⁻ z in B,F z)=∫⁻y:ℝ,∫⁻x:ℝ,G ⟨x,y⟩ := by
    rw [←lintegral_indicator bc.measurableSet]
    change (∫⁻z,G z)=_
    let e:=(Complex.measurableEquivRealProd).symm
    have pres:MeasurePreserving e:=Complex.volume_preserving_equiv_real_prod.symm _
    rw [←pres.lintegral_comp_emb e.measurableEmbedding G,Measure.volume_eq_prod]
    exact lintegral_prod_symm' _ (mg.comp e.measurable)
  change _ ≤ ∫⁻z in B,F z
  rw [mass]
  let C:=ENNReal.ofReal ((R-r)^2/H)
  have fibers (y:ℝ) (hy:y∈Icc α β): C ≤ ∫⁻x:ℝ,G ⟨x,y⟩:=by
    let A:={x∈Icc l h|r≤‖X ⟨x,y⟩‖ ∧ ‖X ⟨x,y⟩‖≤R}
    let j:ℝ→ℂ:=fun x=>⟨x,y⟩
    have cj:Continuous j:=by
      have eq:j=fun x:ℝ=>(x:ℂ)+(y:ℂ)*I:=by funext x;exact (Complex.re_add_im ⟨x,y⟩).symm
      rw [eq];fun_prop
    have sub:MapsTo j (Icc l h) Q:=fun _ hx=>⟨hx,hy⟩
    have mA:MeasurableSet A:=((cx.norm.comp cj.continuousOn sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc).measurableSet
    have ray:=ray_crossing_physical_shell_costs_energy lh hp length wide (der y hy) (cd.comp cj.continuousOn sub) (inside y hy) (outside y hy)
    apply ray.trans
    rw [←lintegral_indicator mA]
    apply lintegral_mono
    intro x
    by_cases hit:x∈A
    · have inB:j x∈B:=⟨⟨hit.1,hy⟩,hit.2⟩
      simp only [G,Set.indicator_of_mem hit,Set.indicator_of_mem inB,F,j]
      rfl
    · simp only [Set.indicator_of_notMem hit,zero_le]
  have bound:(∫⁻_y:ℝ in Icc α β,C)≤∫⁻y:ℝ,∫⁻x:ℝ,G ⟨x,y⟩:=by
    rw [←lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro y
    by_cases hy:y∈Icc α β
    · simpa only [Set.indicator_of_mem hy] using fibers y hy
    · simp [hy]
  have m : (∫⁻ _y:ℝ in Icc α β,C)=C*ENNReal.ofReal (β-α):=by simp [Real.volume_Icc]
  rw [←m]
  exact bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rectangle_shell_energy_from_every_ray

