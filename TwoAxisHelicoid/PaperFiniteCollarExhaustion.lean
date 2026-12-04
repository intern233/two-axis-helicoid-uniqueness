import TwoAxisHelicoid.AnnulusBoundarySector
import TwoAxisHelicoid.UnivalentImageDirichletEnergy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex MeasureTheory Filter Topology Function
open scoped ContDiff

theorem finite_interval_escaping_real_derivative {f:ℝ→ℝ}
    (sm:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ f x) (esc:Tendsto f (𝓝[<] 1) atTop):
    ¬ IntegrableOn (fun x=>‖deriv f x‖) (Ioo (0:ℝ) 1):=by
  intro integrable
  let B:=fun x=>‖deriv f x‖
  have upper(x:ℝ)(hx:x∈Ioo (1/2:ℝ) 1):f x≤f (1/2)+∫t in Ioo (0:ℝ) 1,B t:=by
    have sub:Icc (1/2:ℝ) x⊆Ioo (0:ℝ) 1:=fun t ht=>⟨lt_of_lt_of_le (by norm_num) ht.1,ht.2.trans_lt hx.2⟩
    have io:Ioc (1/2:ℝ) x⊆Ioo (0:ℝ) 1:=Ioc_subset_Icc_self.trans sub
    have cmp:=norm_sub_le_integral_of_norm_deriv_le_of_le (f:=f) (B:=B) hx.1.le
      (fun t ht=>(sm t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht=>(sm t (sub (Ioo_subset_Icc_self ht))).differentiableWithinAt)
      (.of_forall fun _ _=>le_rfl) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr (integrable.mono_set io))
    rw [intervalIntegral.integral_of_le hx.1.le,Real.norm_eq_abs] at cmp
    have hi:=setIntegral_mono_set integrable (Eventually.of_forall fun t=>norm_nonneg (deriv f t)) (Eventually.of_forall io)
    exact by linarith [le_abs_self (f x-f (1/2))]
  have near:∀ᶠ x:ℝ in 𝓝[<] 1,x∈Ioo (1/2:ℝ) 1:=Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨t,ht,ha⟩:=(near.and (esc.eventually_gt_atTop (f (1/2)+∫t in Ioo (0:ℝ) 1,B t))).exists
  exact (upper t ht).not_gt ha

theorem complex_square_finite_horizontal_energy_excludes_escape (F:ℂ→ℝ)
    (df:∀p∈openComplexUnitSquare,DifferentiableAt ℝ F p)
    (finite:IntegrableOn (fun p=>‖fderiv ℝ F p 1‖^2) openComplexUnitSquare)
    (esc:∀y∈Ioo (0:ℝ) 1,Tendsto (fun x:ℝ=>F ⟨x,y⟩) (𝓝[<] 1) atTop):False:=by
  let i:=Ioo (0:ℝ) 1
  let B:=fun p:ℂ=>‖fderiv ℝ F p 1‖
  have hm:MeasurableSet openComplexUnitSquare:=Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have vol:volume openComplexUnitSquare≠⊤:=by
    unfold openComplexUnitSquare
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo];norm_num
  have integrable:IntegrableOn B openComplexUnitSquare:=by
    apply ((integrableOn_const (C:=(1:ℝ)) vol).add finite).mono' (measurable_fderiv_apply_const ℝ F (1:ℂ)).norm.aestronglyMeasurable
    filter_upwards with p
    change ‖‖fderiv ℝ F p 1‖‖≤1+‖fderiv ℝ F p 1‖^2
    rw [norm_norm];nlinarith [sq_nonneg (‖fderiv ℝ F p 1‖-1/2)]
  have prodInt:Integrable (fun p:ℝ × ℝ=>B ⟨p.1,p.2⟩) ((volume.restrict i).prod (volume.restrict i)):=by
    have hh:=(Complex.volume_preserving_equiv_real_prod.symm _).integrableOn_comp_preimage
      Complex.measurableEquivRealProd.symm.measurableEmbedding |>.mpr integrable
    rw [Measure.prod_restrict];exact hh
  have pos : volume i ≠ 0 := by simp [i,Real.volume_Ioo]
  obtain ⟨y,hy,hi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos prodInt.prod_left_ae
  let γ := fun t : ℝ => F ⟨t,y⟩
  have ray (t : ℝ) : HasDerivAt (fun x : ℝ => (⟨x,y⟩ : ℂ)) 1 t := by
    have e : (fun x : ℝ => (⟨x,y⟩ : ℂ)) = fun x : ℝ => (x:ℂ)+(y:ℂ)*I := by
      funext x
      apply Complex.ext <;> simp
    rw [e]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y:ℂ)*I)
  have chain (t : ℝ) (ht : t ∈ i) : HasDerivAt γ (fderiv ℝ F ⟨t,y⟩ 1) t :=
    (df ⟨t,y⟩ ⟨ht,hy⟩).hasFDerivAt.comp_hasDerivAt t (ray t)
  apply finite_interval_escaping_real_derivative (fun t ht=>(chain t ht).differentiableAt) (esc y hy)
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=i) measurableSet_Ioo] with t ht
  rw [(chain t ht).deriv]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complex_square_finite_horizontal_energy_excludes_escape
