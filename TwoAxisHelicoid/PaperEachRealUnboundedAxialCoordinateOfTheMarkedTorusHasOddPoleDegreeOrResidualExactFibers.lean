import TwoAxisHelicoid.PaperReflectedNonremovablePunctureHeightsHaveOddPoleOrderOrCofinalExactFibers
import TwoAxisHelicoid.PaperARealPhysicalHeightUnboundedOnItsTrueAxisIsFrequentlyUnboundedInTheActualPuncture
import TwoAxisHelicoid.PaperPunctureDoublePoleModel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped Topology
/-- The measured height primitive, including its additive normalization
and its derivative, is produced in the true affine torus chart. A physical
axis and its half-turn force nonremovability and odd symmetry. -/
theorem a_true_unbounded_odd_torus_height_has_negative_odd_pole_order_or_residual_exact_fibers
    (L:PeriodPair)(Y:PuncturedPeriodTorus L→Fin 3→ℝ)(cy:Continuous Y)
    (hh:∀z∉L.lattice,∀j,HarmonicAt (fun w=>puncturedTorusPullback L Y w j) z)
    (j:Fin 3)(axis:∀b:ℝ,∃q,b<Y q j)
    (symm:∀z∉L.lattice,puncturedTorusPullback L Y (-z) j= -(puncturedTorusPullback L Y z j)):
    ∃H:ℂ→ℂ,(∀z,H (-z)= -H z) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ),HasDerivAt H (torusImmersionForms L Y z j) z ∧ (H z).re=puncturedTorusPullback L Y z j) ∧
      ((∃n:ℤ,n<0 ∧ Odd n ∧ MeromorphicAt H 0 ∧ meromorphicOrderAt H 0=n ∧
        MeromorphicAt (fun z=>torusImmersionForms L Y z j) 0 ∧ meromorphicOrderAt (fun z=>torusImmersionForms L Y z j) 0=(n-1:ℤ)) ∨
      (¬MeromorphicAt H 0 ∧ ∃U:ℕ→Set ℝ,(∀n,IsOpen (U n) ∧ Dense (U n)) ∧ Dense (⋂n,U n) ∧
        ∀a∈⋂n,U n,∀r>0,∃z:ℂ,0<‖z‖ ∧ ‖z‖<r ∧ H z=(a:ℂ))):=by
  obtain ⟨J,link⟩:=torus_coordinate_puncture_primitive L Y hh j
  let H:=fun z:ℂ=>(J z-J (-z))/2
  have odd(z:ℂ):H (-z)= -H z:=by simp only [H,neg_neg];ring
  have tn:Tendsto (fun z:ℂ=>-z) (𝓝[≠] (0:ℂ)) (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [neg_zero] using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz using (neg_ne_zero.mpr hz)
  have hholo:∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℂ H z:=by
    filter_upwards [link,tn.eventually link] with z d e
    exact (d.1.differentiableAt.sub (e.1.differentiableAt.comp z differentiableAt_id.neg)).div_const 2
  have realH:∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).re=puncturedTorusPullback L Y z j:=by
    filter_upwards [link,tn.eventually link,punctured_lattice_regular_near_zero L] with z d e off
    simp only [H,div_ofNat_re,sub_re,d.2,e.2,symm z off]
    ring
  have equal:(fun z=>torusImmersionForms L Y z j)=ᶠ[𝓝[≠](0:ℂ)] deriv H:=by
    have add:(fun z=>puncturedTorusPullback L Y z j)=ᶠ[𝓝[≠](0:ℂ)] (fun z=>0+(H z).re):=realH.mono (fun _ e=>by simpa using e.symm)
    filter_upwards [punctured_germ_eventually_local add,hholo] with z loc d
    change scalarComplexCoefficient (fun z=>puncturedTorusPullback L Y z j) z=deriv H z
    calc
      _=scalarComplexCoefficient (fun w=>0+(H w).re) z:=by unfold scalarComplexCoefficient;rw [loc.fderiv_eq]
      _=deriv H z:=scalarComplexCoefficient_of_real_part d.hasDerivAt 0
  have law:∀ᶠ z in 𝓝[≠] (0:ℂ),HasDerivAt H (torusImmersionForms L Y z j) z ∧ (H z).re=puncturedTorusPullback L Y z j:=by
    filter_upwards [equal,hholo,realH] with z eq d re
    exact ⟨eq.symm ▸ d.hasDerivAt,re⟩
  have high:=any_unbounded_true_torus_height_is_frequently_unbounded_in_its_actual_affine_lattice_coordinate L (fun q=>Y q j)
    ((continuous_apply j).comp cy) axis H (by
      filter_upwards [realH,punctured_lattice_regular_near_zero L] with z re off
      simpa [puncturedTorusPullback,off] using re)
  obtain ⟨r,rp,df⟩:=Metric.mem_nhdsWithin_iff.mp hholo
  refine ⟨H,odd,law,?_⟩
  rcases a_nonremovable_odd_axial_puncture_height_has_odd_pole_degree_or_residual_exact_fibers rp
    (fun z p q=>df ⟨mem_ball_zero_iff.mpr q,norm_pos_iff.mp p⟩) (Eventually.of_forall odd) high with ⟨mer,n,neg,par,order⟩|essential
  · have od:=meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=n) (by exact_mod_cast neg.ne) order
    exact Or.inl ⟨n,neg,par,mer,order,mer.deriv.congr equal.symm,(meromorphicOrderAt_congr equal).trans od⟩
  · exact Or.inr essential
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_unbounded_odd_torus_height_has_negative_odd_pole_order_or_residual_exact_fibers
