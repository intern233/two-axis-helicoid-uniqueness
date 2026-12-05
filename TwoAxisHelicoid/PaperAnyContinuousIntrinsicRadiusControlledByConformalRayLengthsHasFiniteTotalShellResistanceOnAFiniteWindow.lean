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

private theorem radius_crossing_length {F:ℝ→ℝ} {D:ℝ→E3} {x y a b:ℝ}
    (xy:x≤y) (ab:a<b)
    (continuous:ContinuousOn F (Icc x y))
    (path:∀u∈Icc x y,∀v∈Icc x y,u≤v→F u-F v≤∫t in u..v,‖D t‖) (cd:ContinuousOn D (Icc x y))
    (inside:F y≤a) (outside:b≤F x) :
    ENNReal.ofReal (b-a) ≤ ∫⁻t in {t∈Icc x y|a≤F t ∧ F t≤b},ENNReal.ofReal (‖D t‖) := by
  obtain ⟨u,v,xu,uv,vy,cutU,cutV,between⟩:=actual_subinterval_crosses_closed_band
    (f:=fun t=> -F t) xy (neg_le_neg ab.le) continuous.neg (neg_le_neg outside) (neg_le_neg inside)
  have atU:F u=b:=neg_injective cutU
  have atV:F v=a:=neg_injective cutV
  have sub:Icc u v⊆Icc x y:=Icc_subset_Icc xu vy
  have delta:b-a≤∫t in u..v,‖D t‖:=by
    rw [←atU,←atV]
    exact path u (sub ⟨le_rfl,uv⟩) v (sub ⟨uv,le_rfl⟩) uv
  have ii:IntegrableOn (fun t=>‖D t‖) (Ioc u v):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le uv).mp ((cd.mono sub).norm.intervalIntegrable_of_Icc uv)
  calc
    ENNReal.ofReal (b-a) ≤ ENNReal.ofReal (∫t in u..v,‖D t‖) := ENNReal.ofReal_le_ofReal delta
    _ = ∫⁻t in Ioc u v,ENNReal.ofReal (‖D t‖) := by
      rw [intervalIntegral.integral_of_le uv]
      exact ofReal_integral_eq_lintegral_ofReal ii (.of_forall fun _=>norm_nonneg _)
    _ ≤ _ := by
      apply lintegral_mono_set
      intro t ht
      obtain ⟨l,h⟩:=between t (Ioc_subset_Icc_self ht)
      exact ⟨sub (Ioc_subset_Icc_self ht),neg_le_neg_iff.mp h,neg_le_neg_iff.mp l⟩

private theorem rectangle_radius_crossing_length {X:ℂ→ℝ} {D:ℂ→E3} {l h α β r R:ℝ}
    (lh:l≤h) (wide:r<R)
    (cx:ContinuousOn X ((Icc l h) ×ℂ (Icc α β)))
    (cd:ContinuousOn D ((Icc l h) ×ℂ (Icc α β))) (md:Measurable D)
    (der:∀y∈Icc α β,∀u∈Icc l h,∀v∈Icc l h,u≤v→X ⟨u,y⟩-X ⟨v,y⟩≤∫t in u..v,‖D ⟨t,y⟩‖)
    (inside:∀y∈Icc α β,X ⟨h,y⟩≤r) (outside:∀y∈Icc α β,R≤X ⟨l,y⟩) :
    ENNReal.ofReal (R-r) * ENNReal.ofReal (β-α) ≤
      ∫⁻z in {z∈((Icc l h) ×ℂ (Icc α β))|X z∈Icc r R},ENNReal.ofReal (‖D z‖) := by
  let Q:=(Icc l h) ×ℂ (Icc α β)
  let B:={z∈Q|X z∈Icc r R}
  let F:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖D z‖)
  let G:=B.indicator F
  have qcl:IsClosed Q:=by exact isClosed_Icc.reProdIm isClosed_Icc
  have bc:IsClosed B:=cx.preimage_isClosed_of_isClosed qcl isClosed_Icc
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
    let A:={x∈Icc l h|r≤X ⟨x,y⟩ ∧ X ⟨x,y⟩≤R}
    let j:ℝ→ℂ:=fun x=>⟨x,y⟩
    have cj:Continuous j:=by
      have eq:j=fun x:ℝ=>(x:ℂ)+(y:ℂ)*I:=by funext x;exact (Complex.re_add_im ⟨x,y⟩).symm
      rw [eq];fun_prop
    have sub:MapsTo j (Icc l h) Q:=fun _ hx=>⟨hx,hy⟩
    have mA:MeasurableSet A:=((cx.comp cj.continuousOn sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc).measurableSet
    have ray:=radius_crossing_length lh wide (cx.comp cj.continuousOn sub) (der y hy) (cd.comp cj.continuousOn sub) (inside y hy) (outside y hy)
    apply ray.trans
    change (∫⁻t in A,ENNReal.ofReal ‖D ⟨t,y⟩‖) ≤ _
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

/-- The squared width of a shell crossed by a length-controlled radius is controlled by its
actual conformal parameter area and its Dirichlet energy. -/
theorem rectangle_intrinsic_width_squared_le_parameter_mass_times_dirichlet_energy
    {X:ℂ→ℝ} {D:ℂ→E3} {l h α β r R:ℝ} (lh:l≤h) (wide:r<R)
    (cx:ContinuousOn X ((Icc l h) ×ℂ (Icc α β)))
    (cd:ContinuousOn D ((Icc l h) ×ℂ (Icc α β))) (md:Measurable D)
    (der:∀y∈Icc α β,∀u∈Icc l h,∀v∈Icc l h,u≤v→X ⟨u,y⟩-X ⟨v,y⟩≤∫t in u..v,‖D ⟨t,y⟩‖)
    (inside:∀y∈Icc α β,X ⟨h,y⟩≤r) (outside:∀y∈Icc α β,R≤X ⟨l,y⟩) :
    let B:={z∈((Icc l h) ×ℂ (Icc α β))|X z∈Icc r R}
    (ENNReal.ofReal (R-r)*ENNReal.ofReal (β-α))^2 ≤
      volume B*(∫⁻z in B,ENNReal.ofReal (‖D z‖^2)):=by
  intro B
  have lower:=rectangle_radius_crossing_length lh wide cx cd md der inside outside
  exact (pow_le_pow_left' lower 2).trans (by simpa only [Measure.restrict_apply_univ] using squared_lintegral_le_mass_mul_energy (volume.restrict B) D md)
/-- In any finite conformal window, the reciprocals of the area densities
of disjoint crossed shells have finite sum, uniformly over their choice. -/
theorem finite_conformal_window_bounds_inverse_shell_resistances_for_every_radius_controlled_by_actual_horizontal_path_lengths
    (X:ℂ→ℝ) (D:ℂ→E3) {A α β:ℝ} (ap:0<A) (ab:α<β)
    (cx:ContinuousOn X ((Ioo 0 A) ×ℂ (Icc α β))) (cd:ContinuousOn D ((Ioo 0 A) ×ℂ (Icc α β)))
    (md:Measurable D)
    (der:∀y∈Icc α β,∀u∈Ioo (0:ℝ) A,∀v∈Ioo (0:ℝ) A,u≤v→X ⟨u,y⟩-X ⟨v,y⟩≤∫t in u..v,‖D ⟨t,y⟩‖)
    (esc:∀B:ℝ,∃δ:ℝ,0<δ ∧ ∀z:ℂ,0<z.re→z.re<δ→z.im∈Icc α β→B<X z)
    (mass:ℝ→ℝ→ℝ≥0∞)
    (bounds:∀r R:ℝ,(∫⁻z in {z∈((Ioo 0 A) ×ℂ (Icc α β))|X z∈Icc r R},ENNReal.ofReal (‖D z‖^2))≤mass r R):
    ∃H>0,∀r R:ℕ→ℝ,(∀i,H≤r i ∧ r i<R i)→(Pairwise fun i j=>Disjoint (Icc (r i) (R i)) (Icc (r j) (R j)))→
      (∑'i,(ENNReal.ofReal (R i-r i))^2/mass (r i) (R i))<⊤:=by
  let d:=A/2
  have dp:0<d:=half_pos ap
  have da:d<A:=half_lt_self ap
  let e(y:ℝ):ℂ:=⟨d,y⟩
  have ce:Continuous e:=by
    have eq:e=fun y:ℝ=>(d:ℂ)+(y:ℂ)*I:=by funext y;exact (Complex.re_add_im ⟨d,y⟩).symm
    rw [eq];fun_prop
  have cs:ContinuousOn (X ∘ e) (Icc α β):=cx.comp ce.continuousOn (fun _ hy=>⟨⟨dp,da⟩,hy⟩)
  obtain ⟨C,bound⟩:=isCompact_Icc.exists_bound_of_continuousOn cs
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro r R hw hd
  choose δ hδ far using fun i=>esc (R i)
  let l(i:ℕ):=min (δ i) d/2
  have lp(i:ℕ):0<l i:=half_pos (lt_min (hδ i) dp)
  have ld(i:ℕ):l i<d:=by dsimp [l];linarith [min_le_right (δ i) d]
  have lg(i:ℕ):l i<δ i:=by dsimp [l];linarith [min_le_left (δ i) d,hδ i]
  let Q(i:ℕ):=Icc (l i) d ×ℂ Icc α β
  let E(i:ℕ):={z∈Q i|X z∈Icc (r i) (R i)}
  have sx(i:ℕ):Icc (l i) d⊆Ioo (0:ℝ) A:=fun _ h=>⟨(lp i).trans_le h.1,h.2.trans_lt da⟩
  have sub(i:ℕ):Q i⊆Ioo 0 A ×ℂ Icc α β:=fun _ hz=>⟨sx i hz.1,hz.2⟩
  have closed(i:ℕ):IsClosed (E i):=(cx.mono (sub i)).preimage_isClosed_of_isClosed (isClosed_Icc.reProdIm isClosed_Icc) isClosed_Icc
  let v:=ENNReal.ofReal (β-α)
  have vp:0<v:=ENNReal.ofReal_pos.mpr (sub_pos.mpr ab)
  let w(i:ℕ):=ENNReal.ofReal (R i-r i)
  have wp(i:ℕ):0<w i:=ENNReal.ofReal_pos.mpr (sub_pos.mpr (hw i).2)
  have use(i:ℕ): (w i)^2/mass (r i) (R i)*v^2 ≤ volume (E i):=by
    have low:=rectangle_intrinsic_width_squared_le_parameter_mass_times_dirichlet_energy
      (X:=X) (D:=D) (ld i).le (hw i).2 (cx.mono (sub i)) (cd.mono (sub i)) md
      (fun y hy u hu v hv=>der y hy u (sx i hu) v (sx i hv))
      (fun y hy=>((le_abs_self _).trans (bound y hy)).trans ((le_max_left _ _).trans (hw i).1))
      (fun y hy=>(far i ⟨l i,y⟩ (lp i) (lg i) hy).le)
    have subE:E i⊆{z∈((Ioo 0 A) ×ℂ (Icc α β))|X z∈Icc (r i) (R i)}:=fun _ hz=>⟨sub i hz.1,hz.2⟩
    have actual:(∫⁻z in E i,ENNReal.ofReal (‖D z‖^2))≤mass (r i) (R i):=
      (lintegral_mono_set subE).trans (bounds _ _)
    have product:(w i)^2*v^2≤volume (E i)*mass (r i) (R i):=
      (mul_pow (w i) v 2).ge.trans (low.trans (mul_le_mul_right actual _))
    by_cases top:mass (r i) (R i)=⊤
    · simp [top]
    have nz:mass (r i) (R i)≠0:=by
      intro eq
      rw [eq,mul_zero] at product
      exact (mul_ne_zero (pow_ne_zero _ (wp i).ne') (pow_ne_zero _ vp.ne')) (le_zero_iff.mp product)
    rw [div_eq_mul_inv,mul_right_comm,←div_eq_mul_inv,ENNReal.div_le_iff nz top]
    exact product
  have dis:Pairwise fun i j=>Disjoint (E i) (E j):=by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj=>disjoint_left.mp (hd ne) hi.2 hj.2
  have inside:(⋃i,E i)⊆Icc (0:ℝ) A ×ℂ Icc α β:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact ⟨⟨(sub i hi.1).1.1.le,(sub i hi.1).1.2.le⟩,hi.1.2⟩
  have sum: (∑'i,(w i)^2/mass (r i) (R i))*v^2 < ⊤:=by
    rw [←ENNReal.tsum_mul_right]
    apply (ENNReal.tsum_le_tsum use).trans_lt
    rw [←measure_iUnion dis (fun i=>(closed i).measurableSet)]
    exact (measure_mono inside).trans_lt (isCompact_Icc.reProdIm isCompact_Icc).measure_lt_top
  by_contra! bad
  have eq:(∑'i,(w i)^2/mass (r i) (R i))=⊤:=top_unique bad
  rw [eq,ENNReal.top_mul (pow_ne_zero _ vp.ne')] at sum
  exact lt_irrefl _ sum
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_conformal_window_bounds_inverse_shell_resistances_for_every_radius_controlled_by_actual_horizontal_path_lengths
