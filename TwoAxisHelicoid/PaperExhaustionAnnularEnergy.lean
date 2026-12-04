import TwoAxisHelicoid.PaperFiniteCollarExhaustion
import TwoAxisHelicoid.PaperInnerCollarSquare
import TwoAxisHelicoid.RawRoundAnnularCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex
open scoped ContDiff Manifold

theorem scalar_dirichlet_energy_in_holomorphic_square {U:Set ℂ} (f:ℂ→ℝ)
    (df:∀z∈U,DifferentiableAt ℝ f z) (energy:IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) U)
    {E:ℂ→ℂ} (hol:∀p∈openComplexUnitSquare,DifferentiableAt ℂ E p) (inj:InjOn E openComplexUnitSquare)
    (maps:MapsTo E openComplexUnitSquare U):
    IntegrableOn (fun p=>‖fderiv ℝ (f ∘ E) p 1‖^2) openComplexUnitSquare:=by
  have hm:MeasurableSet openComplexUnitSquare:=Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have area := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
    (fun p hp=>((hol p hp).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) inj (fun z:ℂ=>‖fderiv ℝ f z‖^2)).mp (energy.mono_set (maps.image_subset))
  apply area.mono' ((measurable_fderiv_apply_const ℝ (f ∘ E) (1:ℂ)).norm.pow_const _).aestronglyMeasurable
  apply (ae_restrict_iff' hm).mpr
  apply ae_of_all
  intro p hp
  change ‖‖fderiv ℝ (f ∘ E) p 1‖^2‖≤|(fderiv ℝ E p).det| *‖fderiv ℝ f (E p)‖^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),holomorphic_real_jacobian (hol p hp),abs_of_nonneg (sq_nonneg _)]
  have der: fderiv ℝ E p 1=deriv E p:=by
    rw [((hol p hp).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv];simp
  rw [fderiv_comp p (df _ (maps hp)) ((hol p hp).restrictScalars ℝ),ContinuousLinearMap.comp_apply,der]
  have le:=(fderiv ℝ f (E p)).le_opNorm (deriv E p)
  calc
    _ ≤ (‖fderiv ℝ f (E p)‖*‖deriv E p‖)^2:=pow_le_pow_left₀ (norm_nonneg _) le _
    _ = _:=by ring

theorem inner_radius_zero_of_finite_dirichlet_exhaustion {r R:ℝ} (r0:0≤r) (lt:r<R)
    (f:ℂ→ℝ) (df:∀z:ℂ,r<‖z‖→‖z‖<R→DifferentiableAt ℝ f z)
    (energy:IntegrableOn (fun z=>‖fderiv ℝ f z‖^2) {z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (escape:∀B:ℝ,∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→B<f z):r=0:=by
  by_contra ne
  obtain ⟨E,hol,inj,maps,rim⟩:=positive_inner_circle_square (lt_of_le_of_ne r0 (Ne.symm ne)) lt
  apply complex_square_finite_horizontal_energy_excludes_escape (f ∘ E) (fun p hp=>(df _ (maps p hp).1 (maps p hp).2).comp p ((hol p hp).restrictScalars ℝ))
  · exact scalar_dirichlet_energy_in_holomorphic_square f (fun _ h=>df _ h.1 h.2) energy hol inj maps
  · intro y hy
    apply Filter.tendsto_atTop.mpr
    intro B
    obtain ⟨t,ht,endBd⟩:=escape B
    have ints:∀ᶠ x:ℝ in 𝓝[<] 1,x∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [(rim y) (gt_mem_nhds ht),ints] with x hx hi
    exact (endBd _ (maps ⟨x,y⟩ ⟨hi,hy⟩).1 hx).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.inner_radius_zero_of_finite_dirichlet_exhaustion
