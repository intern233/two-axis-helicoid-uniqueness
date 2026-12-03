import TwoAxisHelicoid.HarmonicChartWeingartenFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Function Filter Topology Laplacian InnerProductSpace
open scoped Topology ContDiff
noncomputable section

theorem conformal_tangent_parseval {A B n W:Fin 3→ℝ} {g:ℝ}
    (gp:0<g) (aa:A ⬝ᵥ A=g) (bb:B ⬝ᵥ B=g) (ab:A ⬝ᵥ B=0) (nn:n ⬝ᵥ n=1)
    (na:n ⬝ᵥ A=0) (nb:n ⬝ᵥ B=0):
    (A ⬝ᵥ W)^2+(B ⬝ᵥ W)^2=g*((W ⬝ᵥ W)-(n ⬝ᵥ W)^2):=by
  have ba:=(dotProduct_comm B A).trans ab
  have an:=(dotProduct_comm A n).trans na
  have bn:=(dotProduct_comm B n).trans nb
  have eq:g • W=(A ⬝ᵥ W) • A+(B ⬝ᵥ W) • B+(g*(n ⬝ᵥ W)) • n:=by
    apply sub_eq_zero.mp
    apply conformal_triple_orthogonal_zero gp aa bb ab nn na nb <;>
      simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,aa,bb,ab,ba,nn,na,nb,an,bn] <;> ring
  have h:=congrArg (fun u=>u ⬝ᵥ W) eq
  simp only [smul_dotProduct,add_dotProduct,smul_eq_mul] at h
  linear_combination -h

/-- The smooth logarithmic radial field has exactly the positive radial
tilt density on an actual conformal harmonic chart; its formula remains
nonsingular at the origin. The factor 4 is for log rather than half-log. -/
theorem log_regularized_radius_laplacian_harmonic_immersion {X:ℂ→Fin 3→ℝ} {z:ℂ}
    (harm:∀ k,HarmonicAt (fun w=>X w k) z)
    (conf:ConformalCoordinateDerivatives X z) (inj:Injective (fderiv ℝ X z)):
    (Δ (fun w=>Real.log (1+X w ⬝ᵥ X w))) z =
      4*(planePartial 1 X z ⬝ᵥ planePartial 1 X z)*(1+(harmonicChartNormal X z ⬝ᵥ X z)^2)/(1+X z ⬝ᵥ X z)^2:=by
  let S:=fun w=>X w ⬝ᵥ X w
  let T:=fun w=>1+S w
  have xa:AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr (fun k=>_root_.HarmonicAt.analyticAt (harm k))
  have sa:AnalyticAt ℝ S z:=(spatialDotBilinear.analyticAt_bilinear (X z,X z)).comp₂ xa xa
  have ta:AnalyticAt ℝ T z:=analyticAt_const.add sa
  have pos (w:ℂ):0<T w:=by
    change 0<1+X w ⬝ᵥ X w
    have h:0≤X w ⬝ᵥ X w:=by simpa only [star_trivial] using dotProduct_star_self_nonneg (X w)
    linarith
  have la:AnalyticAt ℝ (fun w=>Real.log (T w)) z:=by
    have q := (analyticAt_log (pos z)).comp ta
    exact q
  have first (v:ℂ):planePartial v (fun w=>Real.log (T w))=ᶠ[𝓝 z](fun w=>planePartial v T w/T w):=by
    filter_upwards [ta.eventually_analyticAt] with w hw
    have dd:=(Real.hasDerivAt_log (pos w).ne').hasFDerivAt.comp w hw.differentiableAt.hasFDerivAt
    have h:=congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) dd.fderiv
    change planePartial v (fun x=>Real.log (T x)) w=planePartial v T w*(T w)⁻¹ at h
    simpa only [div_eq_mul_inv] using h
  have second (v:ℂ):planePartial v (planePartial v (fun w=>Real.log (T w))) z=
      (planePartial v (planePartial v T) z*T z-(planePartial v T z)^2)/(T z)^2:=by
    have eh:=(first v).fderiv_eq (𝕜:=ℝ)
    have dinv:=(hasDerivAt_inv (pos z).ne').hasFDerivAt.comp z ta.differentiableAt.hasFDerivAt
    have de:=((planePartial_analyticAt ta v).differentiableAt.hasFDerivAt.mul dinv)
    change fderiv ℝ _ z v=_
    rw [eh]
    simp only [div_eq_mul_inv]
    change (fderiv ℝ (planePartial v T * ((fun y : ℝ => y⁻¹) ∘ T)) z) v = _
    rw [de.fderiv]
    change (planePartial v T z)*(planePartial v T z* -((T z)^2)⁻¹)+(T z)⁻¹*planePartial v (planePartial v T) z=_
    field_simp [(pos z).ne']
    ring
  have firstT (v:ℂ):planePartial v T=planePartial v S:=by
    funext w
    exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) (fderiv_const_add (𝕜:=ℝ) (f:=S) (x:=w) (1:ℝ))
  have A (v:ℂ):planePartial v T z=2*(planePartial v X z ⬝ᵥ X z):=by
    rw [firstT]
    change planePartial v (fun w=>X w ⬝ᵥ X w) z=_
    rw [planePartial_dot xa.differentiableAt xa.differentiableAt,dotProduct_comm (X z)]
    ring
  obtain ⟨_,gp,ab,ortho,_,nn,na,nb⟩:=harmonicChartNormal_data xa conf inj
  have parse:=conformal_tangent_parseval (W:=X z) gp rfl ab.symm ortho nn na nb
  have g:planePartial 1 (planePartial 1 T) z+planePartial I (planePartial I T) z=4*(planePartial 1 X z ⬝ᵥ planePartial 1 X z):=by
    rw [firstT,firstT,←laplacian_plane_partials sa]
    change (Δ (fun w=>X w ⬝ᵥ X w)) z=_
    rw [spatial_laplacian_dot xa xa,harmonic_coordinate_laplacian_zero harm,zero_dotProduct,dotProduct_zero,←ab]
    ring
  change (Δ (fun w=>Real.log (T w))) z=_
  rw [laplacian_plane_partials la,second,second,A,A]
  change _ = 4*(planePartial 1 X z ⬝ᵥ planePartial 1 X z)*(1+(harmonicChartNormal X z ⬝ᵥ X z)^2)/(T z)^2
  field_simp [(pos z).ne']
  dsimp only [T,S] at *
  nlinarith only [g,parse,congrArg (fun k=>k*(1+X z ⬝ᵥ X z)) g]
end
end TwoAxisHelicoid.Paper
