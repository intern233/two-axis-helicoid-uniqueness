import TwoAxisHelicoid.PaperConformalDiskCurvatureAtPoint
import TwoAxisHelicoid.PaperPhysicalConformalDerivativeIdentities
import TwoAxisHelicoid.PaperSmoothContactCurvatureAlgebra
import TwoAxisHelicoid.PaperHarmonicQuadraticContactModes
import TwoAxisHelicoid.PaperAffineHeightConjugateJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- A quadratic contact for an affine height and a small conjugate-height
perturbation directly controls actual principal curvature at the point.
No surrounding curvature bound or a priori graph scale is required. -/
theorem actual_disk_curvature_at_affine_flux_contact (Z:ℂ→E3)(F:ℂ→ℂ)(m w:E3)(t:ℝ)(p:cm1OpenDisk 1){C:ℝ}
    (unit:‖m‖=1)(wn:3/4≤‖w‖)(ts:|t|≤1/8)(cp:0≤C)
    (smooth:ContDiffAt ℝ ∞ Z p)(har:HarmonicAt Z p)(imm:Injective (fderiv ℝ Z p))
    (iso:∀ᶠ u in 𝓝 (p:ℂ),inner ℝ (fderiv ℝ Z u 1) (fderiv ℝ Z u I)=0 ∧ ‖fderiv ℝ Z u 1‖=‖fderiv ℝ Z u I‖)
    (an:AnalyticAt ℂ F p)(re:(fun u=>(F u).re)=ᶠ[𝓝 (p:ℂ)] fun u=>inner ℝ (Z u) m)
    (cap:∀ᶠ u in 𝓝 (p:ℂ),(inner ℝ (Z u) w+t*(F u).im)-(inner ℝ (Z p) w+t*(F p).im)≤C*‖Z u-Z p‖^2):
    surfaceCurvatureScale (physicalDiskCartesian Z) p≤8*C:=by
  let D:=fderiv ℝ Z p
  let Q:=fderiv ℝ (fderiv ℝ Z) p
  let A:=D 1
  let B:=D I
  let P:=Q 1 1
  let T:=Q 1 I
  let V(u:ℂ):=inner ℝ (Z u) w+t*(F u).im
  let L:=fderiv ℝ (fderiv ℝ V) p
  have c:=iso.self_of_nhds
  let g:=‖A‖^2
  have gp:0<g:=sq_pos_of_pos (norm_pos_iff.mpr (by intro zero;exact one_ne_zero (imm (zero.trans D.map_zero.symm))))
  have aa:inner ℝ A A=g:=real_inner_self_eq_norm_sq _
  have bn:‖B‖^2=g:=congrArg (fun r:ℝ=>r^2) c.2.symm
  have bb:inner ℝ B B=g:=(real_inner_self_eq_norm_sq _).trans bn
  obtain ⟨sym,harm,tc₁,tc₂⟩:=physical_harmonic_conformal_second_jet_identities smooth har iso
  obtain ⟨first,second⟩:=physical_affine_height_conjugate_jets m w t smooth an re
  have vs:ContDiffAt ℝ ∞ V p:=(smooth.inner ℝ contDiffAt_const).add (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp _ (an.restrictScalars (𝕜:=ℝ)).contDiffAt))
  obtain ⟨critical,hess⟩:=physical_quadratic_support_hessian smooth vs cap
  have zero(v:ℂ):inner ℝ (D v) w-t*inner ℝ (D (I*v)) m=0:=by
    rw [←first];change fderiv ℝ V p v=0;rw [critical];rfl
  have crit₁:inner ℝ A w=t*inner ℝ B m:=by have h:=zero 1;rw [mul_one] at h;exact sub_eq_zero.mp h
  have crit₂:inner ℝ B w= -t*inner ℝ A m:=by
    have h:=zero I
    rw [I_mul_I,map_neg,inner_neg_left] at h
    change inner ℝ B w-t*(-inner ℝ A m)=0 at h
    linarith
  let u:=inner ℝ P w-t*inner ℝ T m
  let v:=inner ℝ T w+t*inner ℝ P m
  have l₁:L 1 1=u:=by simpa only [mul_one] using second 1 1
  have l₂:L I I= -u:=by
    have e:=second I I
    rw [I_mul_I,map_neg,sym,harm,inner_neg_left,inner_neg_left] at e
    exact e.trans (by dsimp [u,P,T];ring)
  have l₃:L 1 I=v:=by
    have e:=second 1 I
    rw [I_mul_I,map_neg,inner_neg_left] at e
    exact e.trans (by dsimp [v,P,T];ring)
  have l₄:L I 1=v:=by
    have e:=second I 1
    rw [mul_one,sym,harm,inner_neg_left] at e
    exact e.trans (by dsimp [v,P,T];ring)
  have modes:=harmonic_contact_modes_bounded D L hess (show ‖D 1‖^2=g from rfl) bn c.1 l₁ l₂ l₃ l₄
  have bound:=conical_normal_second_jet_estimate A B P T m w gp aa bb c.1 unit wn ts (show 0≤2*C by positivity) tc₁ tc₂ crit₁ crit₂ modes.1 modes.2
  rw [actual_disk_curvature_of_physical_conformal_jets Z p smooth g gp aa bb c.1 harm]
  exact bound.trans_eq (by ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_disk_curvature_at_affine_flux_contact
