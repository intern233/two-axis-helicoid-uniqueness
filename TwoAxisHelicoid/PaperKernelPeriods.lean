import TwoAxisHelicoid.PeriodicCoefficientComplexPrimitive
import TwoAxisHelicoid.CoordinateDataSymmetry
import TwoAxisHelicoid.CoordinatePrimitiveUniqueness
import TwoAxisHelicoid.ReflectedPuncturePrimitives
import TwoAxisHelicoid.PuncturedDifferentialResidue

/-!
# The actual complex primitive and period homomorphism of the kernel

This supplies the analytic part of Definition-Proposition 9.5(2).  A complex
primitive is constructed on the whole lattice complement, with no period
vanishing assumption. It is normalized at `1`, and its increments define an
actual additive homomorphism on the lattice, independent of the base point and
of the primitive, commuting with conjugation. The separate identification of a
continuous torus curve's homology class is not encoded as a definition here.
-/

namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped Topology Interval ComplexConjugate
attribute [local irreducible] thetaA

private theorem kernel_primitive_exists {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∃ F : ℂ → ℂ, ∀ z ∉ (rhombicPeriodPair t ht).lattice,
      HasDerivAt F (thetaA t a z) z :=
  periodic_coefficient_unrestricted_complex_primitive ht
    (fun _ hz => thetaA_analyticAt_off_lattice ht a hz)
    (fun z ω hω => thetaA_add_lattice ht a z ⟨ω, hω⟩)

noncomputable def paperKernelPrimitive (t a : ℝ) (ht : 0 < t) (z : ℂ) : ℂ :=
  (kernel_primitive_exists ht a).choose z - (kernel_primitive_exists ht a).choose 1

theorem paperKernelPrimitive_one (t a : ℝ) (ht : 0 < t) :
    paperKernelPrimitive t a ht 1 = 0 := sub_self _

theorem paperKernelPrimitive_hasDerivAt {t : ℝ} (ht : 0 < t) (a : ℝ) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    HasDerivAt (paperKernelPrimitive t a ht) (thetaA t a z) z :=
  ((kernel_primitive_exists ht a).choose_spec z hz).sub_const _

theorem paperKernelPrimitive_analyticAt {t : ℝ} (ht : 0 < t) (a : ℝ) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℂ (paperKernelPrimitive t a ht) z :=
  DifferentiableOn.analyticAt
    (fun _ hw => (paperKernelPrimitive_hasDerivAt ht a hw).differentiableAt.differentiableWithinAt)
    ((rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.mem_nhds hz)

private theorem one_regular {t : ℝ} (ht : 0 < t) :
    (1 : ℂ) ∉ (rhombicPeriodPair t ht).lattice := by
  simpa only [Complex.ofReal_one] using real_not_mem_rhombic_lattice_of_pos ht
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)

private theorem add_regular {t : ℝ} (ht : 0 < t) {z ω : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice)
    (hω : ω ∈ (rhombicPeriodPair t ht).lattice) :
    z+ω ∉ (rhombicPeriodPair t ht).lattice := by
  intro h
  exact hz (by simpa only [add_sub_cancel_right] using (rhombicPeriodPair t ht).lattice.sub_mem h hω)

/-- Increments are independent of the chosen base point on the entire
punctured plane, rather than just on a particular integration strip. -/
theorem paperKernelPrimitive_increment {t : ℝ} (ht : 0 < t) (a : ℝ)
    {z ω : ℂ} (hz : z ∉ (rhombicPeriodPair t ht).lattice)
    (hω : ω ∈ (rhombicPeriodPair t ht).lattice) :
    paperKernelPrimitive t a ht (z+ω)-paperKernelPrimitive t a ht z =
      paperKernelPrimitive t a ht (1+ω) := by
  let F := paperKernelPrimitive t a ht
  have hd (w : ℂ) (hw : w ∉ (rhombicPeriodPair t ht).lattice) :
      HasDerivAt (fun v => F (v+ω)-F v) 0 w := by
    have H := ((paperKernelPrimitive_hasDerivAt ht a (add_regular ht hw hω)).comp w
      ((hasDerivAt_id w).add_const ω)).sub (paperKernelPrimitive_hasDerivAt ht a hw)
    simpa only [Function.comp_def, F, id_eq, Pi.sub_apply, mul_one,
      thetaA_add_lattice ht a w ⟨ω,hω⟩, sub_self] using! H
  have eq := (rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
    (rhombic_punctured_plane_isConnected ht).2
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (one_regular ht)
  simpa only [F, paperKernelPrimitive_one, sub_zero] using eq

/-- The literal complex period map is an additive homomorphism. -/
noncomputable def paperKernelPeriod (t a : ℝ) (ht : 0 < t) :
    (rhombicPeriodPair t ht).lattice →+ ℂ where
  toFun ω := paperKernelPrimitive t a ht (1+(ω : ℂ))
  map_zero' := by simp only [ZeroMemClass.coe_zero, add_zero, paperKernelPrimitive_one]
  map_add' ω ν := by
    have h := paperKernelPrimitive_increment ht a (add_regular ht (one_regular ht) ω.property) ν.property
    change paperKernelPrimitive t a ht (1+((ω : ℂ)+(ν : ℂ))) = _
    rw [← add_assoc]
    linear_combination h

theorem paperKernelPeriod_eq_increment {t : ℝ} (ht : 0 < t) (a : ℝ)
    (ω : (rhombicPeriodPair t ht).lattice) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    paperKernelPeriod t a ht ω =
      paperKernelPrimitive t a ht (z+(ω : ℂ))-paperKernelPrimitive t a ht z :=
  (paperKernelPrimitive_increment ht a hz ω.property).symm

/-- Every other actual complex primitive yields exactly the same increments. -/
theorem paperKernelPeriod_independent_of_primitive {t : ℝ} (ht : 0 < t) (a : ℝ)
    {F : ℂ → ℂ}
    (hF : ∀ z ∉ (rhombicPeriodPair t ht).lattice, HasDerivAt F (thetaA t a z) z)
    (ω : (rhombicPeriodPair t ht).lattice) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    F (z+(ω : ℂ))-F z = paperKernelPeriod t a ht ω := by
  obtain ⟨c, hc⟩ := (rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.exists_eq_add_of_deriv_eq
    (rhombic_punctured_plane_isConnected ht).2
    (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (paperKernelPrimitive_hasDerivAt ht a hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hF w hw).deriv.trans (paperKernelPrimitive_hasDerivAt ht a hw).deriv.symm)
  rw [hc (add_regular ht hz ω.property), hc hz, add_sub_add_right_eq_sub]
  exact (paperKernelPeriod_eq_increment ht a ω hz).symm

/-- The normalized actual primitive has real reflection symmetry. -/
theorem paperKernelPrimitive_conj {t : ℝ} (ht : 0 < t) (a : ℝ) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    paperKernelPrimitive t a ht (conj z) = conj (paperKernelPrimitive t a ht z) := by
  have hd (w : ℂ) (hw : w ∉ (rhombicPeriodPair t ht).lattice) :
      HasDerivAt (fun v => conj (paperKernelPrimitive t a ht (conj v))) (thetaA t a w) w := by
    have hn : conj w ∉ (rhombicPeriodPair t ht).lattice := by
      intro h
      exact hw (by simpa only [conj_conj] using rhombic_conj_mem ht h)
    simpa only [conj_conj, thetaA_conj, Function.comp_def] using!
      (paperKernelPrimitive_hasDerivAt ht a hn).conj_conj
  have eq := (rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.eqOn_of_deriv_eq
    (rhombic_punctured_plane_isConnected ht).2
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (paperKernelPrimitive_hasDerivAt ht a hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv.trans (paperKernelPrimitive_hasDerivAt ht a hw).deriv.symm)
    (one_regular ht) (by simp only [map_one, paperKernelPrimitive_one, map_zero]) hz
  simpa only [conj_conj] using congrArg conj eq

theorem paperKernelPeriod_conj {t : ℝ} (ht : 0 < t) (a : ℝ)
    (ω : (rhombicPeriodPair t ht).lattice) :
    paperKernelPeriod t a ht (rhombicConjEquiv t ht ω) = conj (paperKernelPeriod t a ht ω) := by
  change paperKernelPrimitive t a ht (1+conj (ω : ℂ)) =
    conj (paperKernelPrimitive t a ht (1+(ω : ℂ)))
  simpa only [map_add, map_one] using
    paperKernelPrimitive_conj ht a (add_regular ht (one_regular ht) ω.property)

/-- Residue zero at every actual lattice point, in its translated local
coordinate. `HasPunctureResidue` is the independently developed unique
Laurent-residue characterization by a primitive modulo `c dz/z`. -/
theorem paperKernel_residue_zero {t : ℝ} (ht : 0 < t) (a : ℝ)
    (ω : (rhombicPeriodPair t ht).lattice) :
    HasPunctureResidue (fun z => thetaA t a (z+(ω : ℂ))) 0 := by
  refine ⟨paperKernelPrimitive t a ht, ?_⟩
  filter_upwards [punctured_lattice_regular_near_zero (rhombicPeriodPair t ht)] with z hz
  simpa only [thetaA_add_lattice ht a z ω, zero_div, sub_zero] using
    paperKernelPrimitive_hasDerivAt ht a hz

/-- Compatibility with the ordinary complex integral along a genuine C1
lift whose endpoint displacement is the lattice period. The lift is allowed
to cross multiple fundamental parallelograms. -/
theorem paperKernelPeriod_C1_lift_integral {t : ℝ} (ht : 0 < t) (a : ℝ)
    {γ dγ : ℝ → ℂ} {u v : ℝ}
    (derivative : ∀ s ∈ uIcc u v, HasDerivAt γ (dγ s) s)
    (velocity : ContinuousOn dγ (uIcc u v))
    (off : ∀ s ∈ uIcc u v, γ s ∉ (rhombicPeriodPair t ht).lattice)
    (ω : (rhombicPeriodPair t ht).lattice) (ends : γ v = γ u+(ω : ℂ)) :
    (∫ s : ℝ in u..v, dγ s*thetaA t a (γ s)) = paperKernelPeriod t a ht ω := by
  have integrable : IntervalIntegrable (fun s => dγ s*thetaA t a (γ s)) volume u v := by
    apply ContinuousOn.intervalIntegrable
    apply velocity.mul
    intro s hs
    exact ((thetaA_analyticAt_off_lattice ht a (off s hs)).continuousAt.comp
      (derivative s hs).continuousAt).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ uIcc u v) :
      HasDerivAt (paperKernelPrimitive t a ht ∘ γ) (dγ s*thetaA t a (γ s)) s :=
    (paperKernelPrimitive_hasDerivAt ht a (off s hs)).scomp s (derivative s hs)
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt hd integrable
  rw [Function.comp_apply, Function.comp_apply, ends] at integral
  rw [integral]
  exact (paperKernelPeriod_eq_increment ht a ω (off u left_mem_uIcc)).symm

/-- Actual circle integrals vanish, including circles surrounding essential
singularities; this supplies the zero-residue assertion without a pole-order
assumption. -/
theorem paperKernel_circle_integral_zero {t : ℝ} (ht : 0 < t) (a : ℝ) (z : ℂ) {r : ℝ}
    (hr : 0 < r) (off : Disjoint (Metric.sphere z r) ((rhombicPeriodPair t ht).lattice : Set ℂ)) :
    circleIntegral (thetaA t a) z r = 0 :=
  periodic_coefficient_circle_integral_zero ht
    (fun _ hz => thetaA_analyticAt_off_lattice ht a hz)
    (fun w ω hω => thetaA_add_lattice ht a w ⟨ω,hω⟩) z hr off

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paperKernelPrimitive_increment
#print axioms TwoAxisHelicoid.paperKernelPeriod_independent_of_primitive
#print axioms TwoAxisHelicoid.paperKernelPeriod_conj
