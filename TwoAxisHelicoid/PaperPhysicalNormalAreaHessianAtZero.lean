import TwoAxisHelicoid.PaperPhysicalNormalAreaJet
import TwoAxisHelicoid.NormalGraphEquationBounds

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology
open scoped Topology ContDiff

private def normalAreaRayNumerator (g b c h x y t:ℝ):ℝ:=
  let E:=normalGraphE g b c (t*h) (t*x) (t*y)
  let F:=normalGraphF g b c (t*h) (t*x) (t*y)
  let G:=normalGraphG g b c (t*h) (t*x) (t*y)
  x*(G*x-F*y)+y*(E*y-F*x)+h*(b*(-4*h*b+t*(x^2-y^2))+
    h*((b^2+c^2)/g)*(G+E)+2*c*(-2*h*c+t*x*y))

private theorem normalAreaRay_identity (g b c h x y t:ℝ) :
    x*normalGraphFluxX g b c (t*h) (t*x) (t*y)+y*normalGraphFluxY g b c (t*h) (t*x) (t*y)+
      h*normalGraphSource g b c (t*h) (t*x) (t*y)=
      t*(normalAreaRayNumerator g b c h x y t/normalGraphArea g b c (t*h) (t*x) (t*y)) := by
  simp only [normalGraphFluxX,normalGraphFluxY,normalGraphSource,normalAreaRayNumerator,
    normalGraphE,normalGraphF,normalGraphG,div_eq_mul_inv]
  ring

/-- The actual second derivative of the area integrand, at the zero
normal graph, is the full Jacobi density with coefficient one. -/
theorem physical_normal_graph_hessian_zero (g b c:ℝ) (gp:0<g) (v:PhysicalNormalHeightJet) :
    fderiv ℝ (fderiv ℝ (physicalNormalGraphArea g b c)) 0 v v=
      (v.2 1)^2+(v.2 I)^2-(2*(b^2+c^2)/g)*v.1^2 := by
  let A:=physicalNormalGraphArea g b c
  let P:=normalAreaRayNumerator g b c v.1 (v.2 1) (v.2 I)
  have gr:0<physicalNormalGraphGram g b c 0:=by simpa [physicalNormalGraphGram,normalGraphE,normalGraphF,normalGraphG] using mul_pos gp gp
  have az:A 0=g:=by simp [A,physicalNormalGraphArea,physicalNormalGraphGram,normalGraphE,normalGraphF,normalGraphG,←sq,Real.sqrt_sq gp.le]
  have smooth:ContDiffAt ℝ ∞ A 0:=physicalNormalGraphArea_smoothAt g b c gr
  have ray:HasDerivAt (fun t:ℝ=>t • v) v 0:=by simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const v
  have grad:ContDiffAt ℝ ∞ (fderiv ℝ A) ((0:ℝ) • v):=by simpa using (smooth.fderiv_right (m:=∞) (by simp))
  have ds:=(grad.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ray
  have df:=ds.clm_apply (hasDerivAt_const (0:ℝ) v)
  have dg:DifferentiableAt ℝ (fun t:ℝ=>A (t • v)) 0:=by
    have ha : DifferentiableAt ℝ A ((0:ℝ) • v) := by simpa using smooth.differentiableAt (by simp)
    have hh := ha.comp 0 ray.differentiableAt
    exact hh
  have dp:DifferentiableAt ℝ P 0:=by
    unfold P normalAreaRayNumerator normalGraphE normalGraphG normalGraphF
    fun_prop
  have nonzero:A ((0:ℝ) • v)≠0:=by simpa [az] using gp.ne'
  have rhs:HasDerivAt (fun t:ℝ=>t*(P t/A (t • v))) (P 0/g) 0:=by
    have hh := (hasDerivAt_id (0:ℝ)).mul (dp.div dg nonzero).hasDerivAt
    convert hh using 1
    · rfl
    · simp [az]
  have near:∀ᶠ t:ℝ in 𝓝 0,0<physicalNormalGraphGram g b c (t • v):=by
    have co:Continuous (fun t:ℝ=>physicalNormalGraphGram g b c (t • v)):=by
      unfold physicalNormalGraphGram normalGraphE normalGraphF normalGraphG
      fun_prop
    exact co.continuousAt.tendsto.eventually_const_lt (by simpa using gr)
  have eq:(fun t:ℝ=>fderiv ℝ A (t • v) v)=ᶠ[𝓝 0] fun t:ℝ=>t*(P t/A (t • v)):=by
    filter_upwards [near] with t ht
    rw [physical_normal_graph_area_first_variation g b c (t • v) v ht]
    exact normalAreaRay_identity g b c v.1 (v.2 1) (v.2 I) t
  have lhs:HasDerivAt (fun t:ℝ=>fderiv ℝ A (t • v) v) (fderiv ℝ (fderiv ℝ A) 0 v v) 0:=by
    simpa using df
  rw [lhs.unique (rhs.congr_of_eventuallyEq eq)]
  simp only [P,normalAreaRayNumerator,normalGraphE,normalGraphG,normalGraphF,zero_mul,add_zero,
    zero_pow (by decide : (2:ℕ)≠0)]
  field_simp
  ring

end TwoAxisHelicoid.Paper
