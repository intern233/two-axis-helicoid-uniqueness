import TwoAxisHelicoid.PaperEachEscapingConformalShellConsumesParameterAreaInProportionToItsReciprocalPhysicalDensity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric MeasureTheory
open scoped Topology ENNReal ComplexOrder

/-- In any finite conformal window, the reciprocals of the area densities
of disjoint crossed shells have finite sum, uniformly over their choice. -/
theorem finite_parameter_width_bounds_the_sum_of_inverse_shell_area_densities
    (X D:ℂ→E3) {A α β:ℝ} (ap:0<A) (ab:α<β)
    (cx:ContinuousOn X ((Ioo 0 A) ×ℂ (Icc α β))) (cd:ContinuousOn D ((Ioo 0 A) ×ℂ (Icc α β)))
    (md:Measurable D)
    (der:∀y∈Icc α β,∀x∈Ioo (0:ℝ) A,HasDerivAt (fun t:ℝ=>X ⟨t,y⟩) (D ⟨x,y⟩) x)
    (esc:∀B:ℝ,∃δ:ℝ,0<δ ∧ ∀z:ℂ,0<z.re→z.re<δ→z.im∈Icc α β→B<‖X z‖)
    (mass:ℝ→ℝ→ℝ≥0∞)
    (bounds:∀r R:ℝ,(∫⁻z in {z∈((Ioo 0 A) ×ℂ (Icc α β))|‖X z‖∈Icc r R},ENNReal.ofReal (‖D z‖^2))≤mass r R):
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
  let E(i:ℕ):={z∈Q i|‖X z‖∈Icc (r i) (R i)}
  have sx(i:ℕ):Icc (l i) d⊆Ioo (0:ℝ) A:=fun _ h=>⟨(lp i).trans_le h.1,h.2.trans_lt da⟩
  have sub(i:ℕ):Q i⊆Ioo 0 A ×ℂ Icc α β:=fun _ hz=>⟨sx i hz.1,hz.2⟩
  have closed(i:ℕ):IsClosed (E i):=(cx.mono (sub i)).norm.preimage_isClosed_of_isClosed (isClosed_Icc.reProdIm isClosed_Icc) isClosed_Icc
  let v:=ENNReal.ofReal (β-α)
  have vp:0<v:=ENNReal.ofReal_pos.mpr (sub_pos.mpr ab)
  let w(i:ℕ):=ENNReal.ofReal (R i-r i)
  have wp(i:ℕ):0<w i:=ENNReal.ofReal_pos.mpr (sub_pos.mpr (hw i).2)
  have use(i:ℕ): (w i)^2/mass (r i) (R i)*v^2 ≤ volume (E i):=by
    have low:=conformal_rectangle_shell_width_squared_le_parameter_mass_times_dirichlet_energy
      (X:=X) (D:=D) (ld i).le (hw i).2 (cx.mono (sub i)) (cd.mono (sub i)) md
      (fun y hy x hx=>der y hy x (sx i hx))
      (fun y hy=>(bound y hy).trans ((le_max_left _ _).trans (hw i).1))
      (fun y hy=>(far i ⟨l i,y⟩ (lp i) (lg i) hy).le)
    have subE:E i⊆{z∈((Ioo 0 A) ×ℂ (Icc α β))|‖X z‖∈Icc (r i) (R i)}:=fun _ hz=>⟨sub i hz.1,hz.2⟩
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
#print axioms TwoAxisHelicoid.Paper.finite_parameter_width_bounds_the_sum_of_inverse_shell_area_densities

