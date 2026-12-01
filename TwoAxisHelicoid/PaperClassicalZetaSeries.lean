import TwoAxisHelicoid.CoordinatePrimitiveUniqueness
import TwoAxisHelicoid.SigmaAllIdentities

/-!
# The literal Weierstrass zeta lattice series

This is the series of DLMF 23.2.5, over the actual lattice. Normal convergence,
termwise differentiation, and oddness are proved. Its equality with the
normalized theta realization is then derived, so no dictionary equality is
assumed as an external analytic input.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
attribute [local irreducible] thetaZeta

noncomputable def classicalZetaTerm (w z : ℂ) : ℂ :=
  if w=0 then 0 else 1/(z-w)+1/w+z/w^2

noncomputable def classicalZetaRemainder (L : PeriodPair) (z : ℂ) : ℂ :=
  ∑' w : L.lattice, classicalZetaTerm w z

noncomputable def classicalZetaSeries (L : PeriodPair) (z : ℂ) : ℂ :=
  1/z+classicalZetaRemainder L z

private theorem classicalZetaTerm_bound (r : ℝ) (hr : 0<r) (z w : ℂ)
    (hz : ‖z‖<r) (hw : 2*r≤‖w‖) :
    ‖classicalZetaTerm w z‖≤2*r^2*‖w‖^(-3:ℝ) := by
  have wpos : 0<‖w‖ := by linarith
  have wn : w≠0 := norm_pos_iff.mp wpos
  have zw : z-w≠0 := sub_ne_zero.mpr (by intro h; subst w; linarith)
  have hid : classicalZetaTerm w z=z^2/((z-w)*w^2) := by
    rw [classicalZetaTerm,ite_eq_right wn]
    field_simp
    ring
  have hlow : ‖w‖/2≤‖z-w‖ := by
    rw [norm_sub_rev]
    have h := norm_sub_norm_le w z
    linarith
  rw [hid,norm_div,norm_mul,norm_pow,norm_pow]
  calc
    ‖z‖^2/(‖z-w‖*‖w‖^2) ≤ r^2/((‖w‖/2)*‖w‖^2) := by
      gcongr
    _ = 2*r^2/‖w‖^3 := by field
    _ = 2*r^2*‖w‖^(-3:ℝ) := by norm_cast

/-- Normal convergence is proved on arbitrary bounded neighborhoods, with
only finitely many large terms excluded in the lattice tail estimate. -/
theorem classicalZetaRemainder_locally_uniform (L : PeriodPair) :
    HasSumLocallyUniformly (fun w : L.lattice => classicalZetaTerm w)
      (classicalZetaRemainder L) := by
  apply L.hasSumLocallyUniformly_aux (u := fun r w => 2*r^2*‖(w:ℂ)‖^(-3:ℝ))
  · intro r hr
    exact (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _
  · intro r hr
    refine eventually_atTop.mpr ⟨2*r,?_⟩
    rintro R hR z hz w rfl
    exact classicalZetaTerm_bound r hr z w hz hR


/-- Absolute convergence of exactly the regularized DLMF terms. -/
theorem classicalZetaSeries_absolutely_summable (L : PeriodPair) (z : ℂ) :
    Summable (fun w : L.lattice => ‖classicalZetaTerm w z‖) :=
  (classicalZetaRemainder_locally_uniform L).hasSum.summable.norm

private theorem classicalZetaTerm_hasDerivAt (L : PeriodPair) (w : L.lattice) {z : ℂ}
    (hz : z∉L.lattice) :
    HasDerivAt (classicalZetaTerm w)
      (-(if (w:ℂ)=0 then 0 else 1/(z-w)^2-1/(w:ℂ)^2)) z := by
  unfold classicalZetaTerm
  by_cases hw : (w:ℂ)=0
  · simp only [hw,ite_true,neg_zero]
    exact hasDerivAt_const z (0:ℂ)
  · have hn : z-(w:ℂ)≠0 := sub_ne_zero.mpr (by intro h; exact hz (h ▸ w.property))
    simp only [ite_eq_right hw]
    convert (((hasDerivAt_const z (1:ℂ)).div ((hasDerivAt_id z).sub_const (w:ℂ)) hn).add_const (1/(w:ℂ))).add
      ((hasDerivAt_id z).div_const ((w:ℂ)^2)) using 1
    · rfl
    · simp only [id_eq]
      ring

/-- Differentiability of the actual series follows from normal convergence. -/
theorem classicalZetaRemainder_differentiableOn (L : PeriodPair) :
    DifferentiableOn ℂ (classicalZetaRemainder L) (L.lattice:Set ℂ)ᶜ := by
  refine (classicalZetaRemainder_locally_uniform L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s => .fun_sum fun w _ => ?_) L.isClosed_lattice.isOpen_compl
  exact fun z hz => (classicalZetaTerm_hasDerivAt L w hz).differentiableAt.differentiableWithinAt

theorem classicalZetaRemainder_hasDerivAt (L : PeriodPair) {z : ℂ} (hz : z∉L.lattice) :
    HasDerivAt (classicalZetaRemainder L) (-L.weierstrassPExcept 0 z) z := by
  have hdiff := (classicalZetaRemainder_differentiableOn L).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hconv := ((classicalZetaRemainder_locally_uniform L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s => .fun_sum fun w _ => fun v hv =>
      (classicalZetaTerm_hasDerivAt L w hv).differentiableAt.differentiableWithinAt)
    L.isClosed_lattice.isOpen_compl).tendsto_at hz
  have hsum : HasSum (fun w : L.lattice =>
      -(if (w:ℂ)=0 then 0 else 1/(z-w)^2-1/(w:ℂ)^2))
        (deriv (classicalZetaRemainder L) z) := by
    change Tendsto (fun s : Finset L.lattice => ∑ w ∈ s,
      -(if (w:ℂ)=0 then 0 else 1/(z-w)^2-1/(w:ℂ)^2)) atTop
        (𝓝 (deriv (classicalZetaRemainder L) z))
    convert hconv using 1
    funext s
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun w _ => (classicalZetaTerm_hasDerivAt L w hz).differentiableAt)]
    exact Finset.sum_congr rfl (fun w _ => (classicalZetaTerm_hasDerivAt L w hz).deriv.symm)
  have he := hsum.unique (L.hasSum_weierstrassPExcept 0 z).neg
  exact he ▸ hdiff.hasDerivAt

/-- Termwise differentiation gives the actual lattice Weierstrass function. -/
theorem classicalZetaSeries_hasDerivAt (L : PeriodPair) {z : ℂ} (hz : z∉L.lattice) :
    HasDerivAt (classicalZetaSeries L) (-L.weierstrassP z) z := by
  have zn : z≠0 := by intro h; subst z; exact hz L.lattice.zero_mem
  have h := ((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id z) zn).add (classicalZetaRemainder_hasDerivAt L hz)
  have hp := L.weierstrassPExcept_add (0:L.lattice) z
  simp only [ZeroMemClass.coe_zero,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),div_zero,sub_zero] at hp
  convert h using 1
  · rfl
  · simp only [id_eq]
    linear_combination hp

/-- Oddness is obtained by the genuine bijection w ↦ -w of the lattice. -/
theorem classicalZetaSeries_neg (L : PeriodPair) (z : ℂ) :
    classicalZetaSeries L (-z)=-classicalZetaSeries L z := by
  unfold classicalZetaSeries classicalZetaRemainder
  rw [← (Equiv.neg L.lattice).tsum_eq,neg_add,← tsum_neg]
  congr 1
  · simp
  · apply tsum_congr
    intro w
    simp only [Equiv.neg_apply,NegMemClass.coe_neg,classicalZetaTerm,neg_eq_zero]
    split_ifs with hw
    · simp
    · rw [show -z- -(w:ℂ)=-(z-(w:ℂ)) by ring,neg_sq]
      simp only [div_neg,neg_div]
      ring

/-- The literal DLMF lattice series is the actual theta-realized zeta function. -/
theorem classicalZetaSeries_eq_thetaZeta {t : ℝ} (ht : 0<t) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    classicalZetaSeries (rhombicPeriodPair t ht) z=thetaZeta t z := by
  let L := rhombicPeriodPair t ht
  let D : ℂ → ℂ := fun w => classicalZetaSeries L w-thetaZeta t w
  have hd (w : ℂ) (hw : w∉L.lattice) : HasDerivAt D 0 w := by
    simpa only [D,L,Pi.sub_apply,sub_self] using! (classicalZetaSeries_hasDerivAt L hw).sub
      (thetaZeta_hasDerivAt_of_pos ht ht hw)
  have hn : -z∉L.lattice := by simpa using hz
  have hc := L.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
    (rhombic_punctured_plane_isConnected ht).2
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz hn
  have hneg : D (-z)=-D z := by dsimp [D]; rw [classicalZetaSeries_neg,thetaZeta_neg]; ring
  rw [hneg] at hc
  change classicalZetaSeries L z-thetaZeta t z=-(classicalZetaSeries L z-thetaZeta t z) at hc
  linear_combination (1/2:ℂ)*hc

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.classicalZetaSeries_hasDerivAt
#print axioms TwoAxisHelicoid.classicalZetaSeries_eq_thetaZeta
