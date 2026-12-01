import TwoAxisHelicoid.PaperCenteredEndDisks
import TwoAxisHelicoid.ThinSlabPositiveDilation

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace

/-- Actual centered closed minimal disks in every positive homothety,
with the compact-core radius scaled by precisely the same factor.
The regular sphere and its full transversality are part of the output. -/
theorem paper_dilated_centered_disks (s : PaperSurface) :
    ∃ B : ℝ, 0<B ∧ ∀ a : ℝ, 0<a → ∀ r : ℝ, 0<r → ∀ p : s.carrier,
      a*B+5*r≤‖a•coordinateToEuclidean (s.position p)‖ →
      ∃ R∈Ioo (4*r) (5*r),
        let X := fun q => a•coordinateToEuclidean (s.position q)
        let Y := fun q => a•s.position q
        let V := connectedComponentIn (X ⁻¹' ball (X p) R) p
        p∈V ∧ ThinSlabVerticalDisk s.carrier (fun q => Y q-Y p) V (R/2) 2 ∧
        ∀ q : s.carrier, dist (X q) (X p)=R →
          ∃ b : s.carrier, q∈(chartAt ℂ b).source ∧ ∃ v : ℂ,
            ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
              X p-X q⟫≠0 := by
  obtain ⟨B,Bp,disks⟩ := paper_centered_end_disks s
  refine ⟨B,Bp,?_⟩
  intro a ap r rp p far
  have oldfar : B+5*(r/a)≤‖coordinateToEuclidean (s.position p)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap] at far
    apply (mul_le_mul_iff_right₀ ap).mp
    field_simp
    nlinarith
  obtain ⟨R,bounds,pin,disk,transverse⟩ := disks (r/a) (div_pos rp ap) p oldfar
  have dist_eq (q : s.carrier) :
      dist (a•coordinateToEuclidean (s.position q)) (a•coordinateToEuclidean (s.position p))=
        a*dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ap,dist_eq_norm]
  have sets : ((fun q => a•coordinateToEuclidean (s.position q)) ⁻¹'
      ball (a•coordinateToEuclidean (s.position p)) (a*R))=
      (coordinateToEuclidean ∘ s.position) ⁻¹' ball (coordinateToEuclidean (s.position p)) R := by
    ext q
    simp only [mem_preimage,mem_ball,dist_eq,mul_lt_mul_iff_right₀ ap,Function.comp_apply]
  refine ⟨a*R,⟨?_,?_⟩,?_,?_,?_⟩
  · have h := mul_lt_mul_of_pos_left bounds.1 ap
    field_simp at h
    nlinarith
  · have h := mul_lt_mul_of_pos_left bounds.2 ap
    field_simp at h
    nlinarith
  · dsimp only
    rw [sets]
    exact pin
  · dsimp only
    rw [sets]
    have scaled := disk.positive_dilation ap
    have same : (fun q => a•(s.position q-s.position p))=(fun q => a•s.position q-a•s.position p) := by
      funext q; exact smul_sub _ _ _
    rw [same,show a*(R/2)=a*R/2 by ring] at scaled
    exact scaled
  · intro q hit
    have oldhit : dist (coordinateToEuclidean (s.position q))
        (coordinateToEuclidean (s.position p))=R := by
      change dist (a•coordinateToEuclidean (s.position q))
        (a•coordinateToEuclidean (s.position p))=a*R at hit
      rw [dist_eq] at hit
      exact (mul_left_cancel₀ ap.ne') hit
    exact positive_dilation_transverse_at s.regular_charts ap q p (transverse q oldhit)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_dilated_centered_disks
