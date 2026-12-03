import TwoAxisHelicoid.PaperExteriorCentralGaussCone

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian Bornology
open scoped Topology InnerProductSpace
noncomputable section

/-- If all wrong-side Gauss values on one half of a genuine end lie inside
a physical Euclidean double cone, a fixed signed logarithmic Gauss lower
bound holds on the entire half-end. -/
theorem actual_height_half_end_weak_sign_of_physical_cone {X : ℂ→Fin 3→ℝ}
    {R A B b m₀ : ℝ} (direct upper : Bool) (Ap : 0≤A) (Bp : 0≤B)
    (H : ∀ z : ℂ,R<‖z‖ → ∀ i,HarmonicAt (fun w=>X w i) z)
    (C : ∀ z : ℂ,R<‖z‖ → ConformalCoordinateDerivatives X z)
    (height : ∀ z : ℂ,R<‖z‖ → (fun w=>X w 2)=ᶠ[𝓝 z] fun w=>w.re+b)
    (badCone : ∀ z : ℂ,R<‖z‖ → (if upper then 0<z.im else z.im<0) →
      m₀<Real.log ‖centralGaussSide direct X z‖ → centralHorizontalSquare X z≤(A+B*|X z 2|)^2)
    (axis : ∀ z : ℂ,R<‖z‖ → z.im=0 → Real.log ‖centralGaussSide direct X z‖≤m₀) :
    ∃ M : ℝ, 0≤M ∧ ∀ᶠ z in cobounded ℂ, (if upper then 0<z.im else z.im<0) →
      -M ≤ (if direct then (-1:ℝ) else 1)*Real.log ‖immersionGaussMap X z‖ := by
  let h:=fun z : ℂ=>if upper then z.im else -z.im
  have ch : Continuous h := by
    cases upper
    · exact continuous_im.neg
    · exact continuous_im
  have sign_ (z : ℂ) : 0<h z ↔ (if upper then 0<z.im else z.im<0) := by
    cases upper <;> simp [h]
  obtain ⟨M,Mp,bound⟩:=exterior_actual_gauss_side_of_bad_locus_cone (A:=A+B*|b|) (B:=B)
    direct ch (add_nonneg Ap (mul_nonneg Bp (abs_nonneg b))) Bp H C height (by
      intro z rz side bz
      apply (badCone z rz ((sign_ z).mp side) bz).trans
      apply pow_le_pow_left₀ (add_nonneg Ap (mul_nonneg Bp (abs_nonneg _)))
      have he : X z 2=z.re+b := (height z rz).self_of_nhds
      have hl : |X z 2|≤‖z‖+|b| := by
        rw [he]
        exact (abs_add_le _ _).trans (add_le_add (abs_re_le_norm z) le_rfl)
      nlinarith [mul_le_mul_of_nonneg_left hl Bp]
    ) (by
      intro z rz hz
      apply axis z rz
      cases upper <;> simpa [h] using hz)
  refine ⟨M,Mp,?_⟩
  filter_upwards [bound] with z hz side
  have h' := hz ((sign_ z).mpr side)
  cases direct
  · simpa [centralGaussSide,Real.log_inv] using neg_le_neg h'
  · simpa [centralGaussSide] using neg_le_neg h'

end
end TwoAxisHelicoid.Paper
