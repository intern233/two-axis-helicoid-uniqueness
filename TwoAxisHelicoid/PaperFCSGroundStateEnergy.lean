import TwoAxisHelicoid.PaperCKMRLogRadiusAlgebra
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- Squared Euclidean gradient in an isothermal coordinate. -/
def planeGradientSq (f : ℂ→ℝ) (z : ℂ) : ℝ :=
  (planePartial 1 f z)^2+(planePartial I f z)^2

/-- The divergence form of the Fischer-Colbrie--Schoen calculation on
the parameter plane. Here h is the reciprocal conformal length density. -/
theorem fcs_ground_state_pointwise {h ζ : ℂ→ℝ} {z : ℂ}
    (ah : AnalyticAt ℝ h z) (hp : 0<h z) (dζ : DifferentiableAt ℝ ζ z) :
    planeGradientSq (fun w => h w*ζ w) z+(Δ (fun w => Real.log (h w))) z*(h z*ζ z)^2 =
    h z^2*planeGradientSq ζ z-ζ z^2*planeGradientSq h z+
      planePartial 1 (fun w => (ζ w*ζ w*h w)*planePartial 1 h w) z+
      planePartial I (fun w => (ζ w*ζ w*h w)*planePartial I h w) z := by
  have expansion (v : ℂ) :
      planePartial v (fun w => (ζ w*ζ w*h w)*planePartial v h w) z =
        (ζ z*ζ z*h z)*planePartial v (planePartial v h) z+
        planePartial v h z*((ζ z*ζ z)*planePartial v h z+
          h z*(ζ z*planePartial v ζ z+ζ z*planePartial v ζ z)) := by
    rw [planePartial_mul (f:=fun w => ζ w*ζ w*h w) (g:=planePartial v h)
      ((dζ.mul dζ).mul ah.differentiableAt) (planePartial_analyticAt ah v).differentiableAt,
      planePartial_mul (f:=fun w => ζ w*ζ w) (dζ.mul dζ) ah.differentiableAt,
      planePartial_mul dζ dζ]
  rw [planeGradientSq,planeGradientSq,planeGradientSq,expansion,expansion,
    planePartial_mul ah.differentiableAt dζ,planePartial_mul ah.differentiableAt dζ,
    plane_laplacian_real_log ah hp,laplacian_plane_partials ah]
  field_simp [hp.ne']
  ring

private theorem fcs_integral_partial_zero {f : ℂ→ℝ} (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) (v : ℂ) : (∫ z, planePartial v f z)=0 := by
  have cd : Continuous (fun z : ℂ => (fderiv ℝ f z) v) := (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have di : Integrable (fun z : ℂ => (fderiv ℝ f z) v) := cd.integrable_of_hasCompactSupport (compact.fderiv_apply ℝ v)
  have fi : Integrable f := smooth.continuous.integrable_of_hasCompactSupport compact
  have eq := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1:ℝ)) (g := f) (v := v)
    (by simp) (by simpa only [one_smul] using di) (by simpa only [one_smul] using fi)
    (by intro z _; exact differentiableAt_const (1:ℝ))
    (fun z _ => smooth.differentiable (by simp) z)
  simpa [planePartial] using eq

private theorem fcs_smooth_near_support {f ψ : ℂ→ℝ}
    (inside : ∀ z∈tsupport ψ, ContDiffAt ℝ ∞ f z)
    (outside : ∀ z∉tsupport ψ, f z=0) : ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈tsupport ψ
  · exact inside z hz
  · exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hz) (fun w hw => outside w hw))

/-- Any compactly supported test on the actual conformal domain satisfies
the ground-state energy identity, including the vanishing flux integrals. -/
theorem fcs_ground_state_integral {h ζ : ℂ→ℝ} (sζ : ContDiff ℝ ∞ ζ) (cζ : HasCompactSupport ζ)
    (regular : ∀ z∈tsupport ζ, AnalyticAt ℝ h z ∧ 0<h z) :
    (∫ z, planeGradientSq (fun w => h w*ζ w) z+(Δ (fun w => Real.log (h w))) z*(h z*ζ z)^2)=
      ∫ z, h z^2*planeGradientSq ζ z-ζ z^2*planeGradientSq h z := by
  let V (v : ℂ) := fun w => (ζ w*ζ w*h w)*planePartial v h w
  have zeroOff {z : ℂ} (out : z∉tsupport ζ) : ζ z=0 := image_eq_zero_of_notMem_tsupport out
  have smooth (v : ℂ) : ContDiff ℝ ∞ (V v) := by
    apply fcs_smooth_near_support (ψ:=ζ)
    · intro z hz
      have Q := (regular z hz).1
      exact (((sζ.contDiffAt.mul sζ.contDiffAt).mul (Q.contDiffAt)).mul ((planePartial_analyticAt Q v).contDiffAt))
    · intro z hz
      simp [V,zeroOff hz]
  have compact (v : ℂ) : HasCompactSupport (V v) := by
    apply HasCompactSupport.intro cζ
    intro z hz
    simp [V,zeroOff hz]
  let F := fun z => h z^2*planeGradientSq ζ z-ζ z^2*planeGradientSq h z
  have dz (z : ℂ) (hz : z∉tsupport ζ) (v : ℂ) : planePartial v ζ z=0 := by
    change fderiv ℝ ζ z v=0
    rw [fderiv_of_notMem_tsupport _ hz]
    rfl
  have Foff (z : ℂ) (hz : z∉tsupport ζ) : F z=0 := by simp [F,planeGradientSq,zeroOff hz,dz z hz]
  have Fsmooth : ContDiff ℝ ∞ F := by
    apply fcs_smooth_near_support (ψ:=ζ) _ Foff
    intro z hz
    have Q := (regular z hz).1
    have sz (v : ℂ) : ContDiffAt ℝ ∞ (planePartial v ζ) z :=
      ((sζ.fderiv_right (by simp)).clm_apply contDiff_const).contDiffAt
    have sh (v : ℂ) : ContDiffAt ℝ ∞ (planePartial v h) z :=
      (planePartial_analyticAt Q v).contDiffAt
    exact (((Q.contDiffAt).pow 2).mul ((sz 1 |>.pow 2).add (sz I |>.pow 2))).sub
      ((sζ.contDiffAt.pow 2).mul ((sh 1 |>.pow 2).add (sh I |>.pow 2)))
  have fi : Integrable F := Fsmooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro cζ Foff)
  have di (v : ℂ) : Integrable (planePartial v (V v)) :=
    (((smooth v).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((compact v).fderiv_apply ℝ v)
  have same : (fun z => planeGradientSq (fun w => h w*ζ w) z+(Δ (fun w => Real.log (h w))) z*(h z*ζ z)^2)=
      fun z => F z+planePartial 1 (V 1) z+planePartial I (V I) z := by
    funext z
    by_cases hz : z∈tsupport ζ
    · exact fcs_ground_state_pointwise (regular z hz).1 (regular z hz).2 (sζ.differentiable (by simp) z)
    · have mulSupport : tsupport (fun w => h w*ζ w)⊆tsupport ζ :=
        closure_minimal (fun w hw => by by_contra outside; exact hw (by simp [zeroOff outside])) (isClosed_tsupport ζ)
      have vSupport (v : ℂ) : tsupport (V v)⊆tsupport ζ :=
        closure_minimal (fun w hw => by by_contra outside; exact hw (by simp [V,zeroOff outside])) (isClosed_tsupport ζ)
      simp [planeGradientSq,planePartial,zeroOff hz,Foff z hz,
        fderiv_of_notMem_tsupport ℝ (fun hmem => hz (mulSupport hmem)),
        fderiv_of_notMem_tsupport ℝ (fun hmem => hz (vSupport 1 hmem)),
        fderiv_of_notMem_tsupport ℝ (fun hmem => hz (vSupport I hmem))]
  rw [same]
  have sumInt : Integrable (fun z => F z + planePartial 1 (V 1) z) := fi.add (di 1)
  rw [integral_add sumInt (di I),integral_add fi (di 1),
    fcs_integral_partial_zero (smooth 1) (compact 1),fcs_integral_partial_zero (smooth I) (compact I),
    add_zero,add_zero]

end TwoAxisHelicoid.Paper
