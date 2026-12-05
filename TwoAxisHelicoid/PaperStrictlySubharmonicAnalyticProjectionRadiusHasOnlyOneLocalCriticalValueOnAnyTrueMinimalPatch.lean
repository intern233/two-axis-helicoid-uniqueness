import TwoAxisHelicoid.PaperAnAnalyticPlanarFunctionHasOneLocalCriticalValueWheneverItsCriticalSetLiesInARegularAnalyticCurve
import TwoAxisHelicoid.AnalyticPlaneLaplacian
import TwoAxisHelicoid.HarmonicLocalMaximum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric InnerProductSpace Laplacian
open scoped Topology ContDiff
/-- At every critical point of a strictly subharmonic real analytic function
of two real variables the critical value is locally unique. -/
theorem a_nonzero_laplacian_traps_the_critical_points_of_a_real_analytic_plane_function_at_one_value
    {f:ℂ→ℝ}{p:ℂ}(af:AnalyticAt ℝ f p)(crit:fderiv ℝ f p=0)(lap:(Δ f) p≠0):
    ∀ᶠ z in 𝓝 p,fderiv ℝ f z=0→f z=f p:=by
  have split:fderiv ℝ (planePartial 1 f) p≠0 ∨ fderiv ℝ (planePartial I f) p≠0:=by
    by_contra! zero
    apply lap;rw [laplacian_plane_partials af]
    simp only [planePartial,zero.1,zero.2,zero_apply,add_zero]
  have useDir(v:ℂ)(yes:fderiv ℝ (planePartial v f) p≠0):∀ᶠ z in 𝓝 p,fderiv ℝ f z=0→f z=f p:=by
    apply regular_analytic_trapping_of_a_planar_critical_set_gives_one_true_local_critical_value af (planePartial_analyticAt af v) (by simp [planePartial,crit]) yes
    exact Eventually.of_forall (fun z zero=>by simp [planePartial,zero])
  exact split.elim (useDir 1) (useDir I)

/-- The radial square of a pair of real harmonic functions is strictly
subharmonic at any point where their joint differential is nonzero. -/
theorem the_square_radius_of_a_nonconstant_rank_harmonic_projection_has_strictly_positive_laplacian
    {f g:ℂ→ℝ}{p:ℂ}(hf:HarmonicAt f p)(hg:HarmonicAt g p)
    (rk:fderiv ℝ f p≠0 ∨ fderiv ℝ g p≠0):
    0<(Δ (fun z=>f z*f z+g z*g z)) p:=by
  have af:=_root_.HarmonicAt.analyticAt hf
  have ag:=_root_.HarmonicAt.analyticAt hg
  have aa:ContDiffAt ℝ 2 (fun z=>f z*f z) p:=hf.1.mul hf.1
  have ab:ContDiffAt ℝ 2 (fun z=>g z*g z) p:=hg.1.mul hg.1
  change 0<(Δ ((fun z=>f z*f z)+(fun z=>g z*g z))) p
  rw [aa.laplacian_add ab,laplacian_mul_plane af af,laplacian_mul_plane ag ag,
    hf.2.self_of_nhds,hg.2.self_of_nhds]
  simp only [Pi.zero_apply,mul_zero,add_zero,zero_add]
  have pos{u:ℂ→ℝ}(nz:fderiv ℝ u p≠0):0<planePartial 1 u p*planePartial 1 u p+planePartial I u p*planePartial I u p:=by
    by_contra! neg
    have z1:planePartial 1 u p=0:=by nlinarith only [neg,sq_nonneg (planePartial I u p),sq_nonneg (planePartial 1 u p)]
    have zi:planePartial I u p=0:=by nlinarith only [neg,sq_nonneg (planePartial I u p),sq_nonneg (planePartial 1 u p)]
    apply nz;ext v
    change fderiv ℝ u p v=0
    have basis:v.re • (1:ℂ)+v.im • I=v:=by apply Complex.ext <;> simp
    change fderiv ℝ u p 1=0 at z1
    change fderiv ℝ u p I=0 at zi
    rw [←basis,map_add,map_smul,map_smul,z1,zi,smul_zero,smul_zero,add_zero]
  rcases rk with fpos|gpos
  · nlinarith only [pos fpos,sq_nonneg (planePartial 1 g p),sq_nonneg (planePartial I g p)]
  · nlinarith only [pos gpos,sq_nonneg (planePartial 1 f p),sq_nonneg (planePartial I f p)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_laplacian_traps_the_critical_points_of_a_real_analytic_plane_function_at_one_value
#print axioms TwoAxisHelicoid.Paper.the_square_radius_of_a_nonconstant_rank_harmonic_projection_has_strictly_positive_laplacian
