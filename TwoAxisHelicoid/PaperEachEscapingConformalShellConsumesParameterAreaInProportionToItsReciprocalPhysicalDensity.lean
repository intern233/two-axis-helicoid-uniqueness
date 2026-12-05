import TwoAxisHelicoid.PaperActualSubintervalCrossesClosedShell
import TwoAxisHelicoid.SquareChartGreen
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TwoAxisHelicoid.AngularDiskEnergy
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open Complex
open scoped Topology Interval ENNReal ComplexOrder

private theorem ray_crossing_length {F D:ℝ→E3} {x y a b:ℝ}
    (xy:x≤y) (ab:a<b)
    (der:∀t∈Icc x y,HasDerivAt F (D t) t) (cd:ContinuousOn D (Icc x y))
    (inside:‖F y‖≤a) (outside:b≤‖F x‖) :
    ENNReal.ofReal (b-a) ≤ ∫⁻t in {t∈Icc x y|a≤‖F t‖ ∧ ‖F t‖≤b},ENNReal.ofReal (‖D t‖) := by
  have continuous:ContinuousOn F (Icc x y):=fun t ht=>(der t ht).continuousAt.continuousWithinAt
  obtain ⟨u,v,xu,uv,vy,cutU,cutV,between⟩:=actual_subinterval_crosses_closed_band
    (f:=fun t=> -‖F t‖) xy (neg_le_neg ab.le) continuous.norm.neg (neg_le_neg outside) (neg_le_neg inside)
  have atU:‖F u‖=b:=neg_injective cutU
  have atV:‖F v‖=a:=neg_injective cutV
  have sub:Icc u v⊆Icc x y:=Icc_subset_Icc xu vy
  have intD:IntervalIntegrable D volume u v:=(cd.mono sub).intervalIntegrable_of_Icc uv
  have distBound:‖F v-F u‖≤ ∫t in u..v,‖D t‖:=by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>der t (sub (by simpa [uIcc_of_le uv] using ht))) intD]
    exact intervalIntegral.norm_integral_le_integral_norm uv
  have delta:b-a≤‖F v-F u‖:=by
    rw [←atU,←atV,←norm_neg (F v-F u),neg_sub]
    exact norm_sub_norm_le _ _

  have ii:IntegrableOn (fun t=>‖D t‖) (Ioc u v):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le uv).mp ((cd.mono sub).norm.intervalIntegrable_of_Icc uv)
  calc
    ENNReal.ofReal (b-a) ≤ ENNReal.ofReal (∫t in u..v,‖D t‖) := ENNReal.ofReal_le_ofReal (delta.trans distBound)
    _ = ∫⁻t in Ioc u v,ENNReal.ofReal (‖D t‖) := by
      rw [intervalIntegral.integral_of_le uv]
      exact ofReal_integral_eq_lintegral_ofReal ii (.of_forall fun _=>norm_nonneg _)
    _ ≤ _ := by
      apply lintegral_mono_set
      intro t ht
      obtain ⟨l,h⟩:=between t (Ioc_subset_Icc_self ht)
      exact ⟨sub (Ioc_subset_Icc_self ht),neg_le_neg_iff.mp h,neg_le_neg_iff.mp l⟩

private theorem rectangle_crossing_length {X D:ℂ→E3} {l h α β r R:ℝ}
    (lh:l≤h) (wide:r<R)
    (cx:ContinuousOn X ((Icc l h) ×ℂ (Icc α β)))
    (cd:ContinuousOn D ((Icc l h) ×ℂ (Icc α β))) (md:Measurable D)
    (der:∀y∈Icc α β,∀x∈Icc l h,HasDerivAt (fun t:ℝ=>X ⟨t,y⟩) (D ⟨x,y⟩) x)
    (inside:∀y∈Icc α β,‖X ⟨h,y⟩‖≤r) (outside:∀y∈Icc α β,R≤‖X ⟨l,y⟩‖) :
    ENNReal.ofReal (R-r) * ENNReal.ofReal (β-α) ≤
      ∫⁻z in {z∈((Icc l h) ×ℂ (Icc α β))|‖X z‖∈Icc r R},ENNReal.ofReal (‖D z‖) := by
  let Q:=(Icc l h) ×ℂ (Icc α β)
  let B:={z∈Q|‖X z‖∈Icc r R}
  let F:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖D z‖)
  let G:=B.indicator F
  have qcl:IsClosed Q:=by exact isClosed_Icc.reProdIm isClosed_Icc
  have bc:IsClosed B:=cx.norm.preimage_isClosed_of_isClosed qcl isClosed_Icc
  have mg:Measurable G:=(ENNReal.measurable_ofReal.comp md.norm).indicator bc.measurableSet
  have mass : (∫⁻ z in B,F z)=∫⁻y:ℝ,∫⁻x:ℝ,G ⟨x,y⟩ := by
    rw [←lintegral_indicator bc.measurableSet]
    change (∫⁻z,G z)=_
    let e:=(Complex.measurableEquivRealProd).symm
    have pres:MeasurePreserving e:=Complex.volume_preserving_equiv_real_prod.symm _
    rw [←pres.lintegral_comp_emb e.measurableEmbedding G,Measure.volume_eq_prod]
    exact lintegral_prod_symm' _ (mg.comp e.measurable)
  change _ ≤ ∫⁻z in B,F z
  rw [mass]
  let C:=ENNReal.ofReal (R-r)
  have fibers (y:ℝ) (hy:y∈Icc α β): C ≤ ∫⁻x:ℝ,G ⟨x,y⟩:=by
    let A:={x∈Icc l h|r≤‖X ⟨x,y⟩‖ ∧ ‖X ⟨x,y⟩‖≤R}
    let j:ℝ→ℂ:=fun x=>⟨x,y⟩
    have cj:Continuous j:=by
      have eq:j=fun x:ℝ=>(x:ℂ)+(y:ℂ)*I:=by funext x;exact (Complex.re_add_im ⟨x,y⟩).symm
      rw [eq];fun_prop
    have sub:MapsTo j (Icc l h) Q:=fun _ hx=>⟨hx,hy⟩
    have mA:MeasurableSet A:=((cx.norm.comp cj.continuousOn sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc).measurableSet
    have ray:=ray_crossing_length lh wide (der y hy) (cd.comp cj.continuousOn sub) (inside y hy) (outside y hy)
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

private theorem squared_lintegral_le_mass_mul_energy {α:Type*} [MeasurableSpace α]
    (μ:Measure α) (D:α→E3) (md:Measurable D):
    (∫⁻x,ENNReal.ofReal ‖D x‖ ∂μ)^2 ≤ μ univ * (∫⁻x,ENNReal.ofReal (‖D x‖^2) ∂μ) := by
  let f (x:α):ℝ≥0∞:=ENNReal.ofReal ‖D x‖
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f:=fun _=>1) (g:=f) aemeasurable_const (ENNReal.measurable_ofReal.comp md.norm).aemeasurable
  simp only [Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_const] at hh
  have hh2:=pow_le_pow_left' hh 2
  rw [mul_pow] at hh2
  simp only [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hh2
  norm_num at hh2
  simpa only [f,ENNReal.ofReal_pow (norm_nonneg _)] using hh2

/-- The squared width of a crossed Euclidean shell is controlled by its
actual conformal parameter area and its Dirichlet energy. -/
theorem conformal_rectangle_shell_width_squared_le_parameter_mass_times_dirichlet_energy
    {X D:ℂ→E3} {l h α β r R:ℝ} (lh:l≤h) (wide:r<R)
    (cx:ContinuousOn X ((Icc l h) ×ℂ (Icc α β)))
    (cd:ContinuousOn D ((Icc l h) ×ℂ (Icc α β))) (md:Measurable D)
    (der:∀y∈Icc α β,∀x∈Icc l h,HasDerivAt (fun t:ℝ=>X ⟨t,y⟩) (D ⟨x,y⟩) x)
    (inside:∀y∈Icc α β,‖X ⟨h,y⟩‖≤r) (outside:∀y∈Icc α β,R≤‖X ⟨l,y⟩‖) :
    let B:={z∈((Icc l h) ×ℂ (Icc α β))|‖X z‖∈Icc r R}
    (ENNReal.ofReal (R-r)*ENNReal.ofReal (β-α))^2 ≤
      volume B*(∫⁻z in B,ENNReal.ofReal (‖D z‖^2)):=by
  intro B
  have lower:=rectangle_crossing_length lh wide cx cd md der inside outside
  exact (pow_le_pow_left' lower 2).trans (by simpa only [Measure.restrict_apply_univ] using squared_lintegral_le_mass_mul_energy (volume.restrict B) D md)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conformal_rectangle_shell_width_squared_le_parameter_mass_times_dirichlet_energy
