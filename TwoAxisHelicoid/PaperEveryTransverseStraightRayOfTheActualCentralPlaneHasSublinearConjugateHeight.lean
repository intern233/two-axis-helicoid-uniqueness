import TwoAxisHelicoid.PaperTheOriginalAxialConjugateIsSublinearAlongARegularTransverseMaterialRay
import TwoAxisHelicoid.PaperOriginalEquatorialConeNormalAndCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff
/-- Regularity away from the origin in the central planes of the actual
blowdowns makes the original axial conjugate sublinear on every genuine
transverse straight ray. Its original normal and conjugate are computed
in the same physical charts. -/
theorem all_actual_central_equators_give_sublinear_conjugate_on_every_transverse_axis_ray
    (s:PaperSurface){m:E3}(all:HasRegularCentralBlowdownEquator s m)
    {K:Set s.carrier}(core:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (unitR:∀q,‖coordinateToEuclidean (R q)‖=1)
    (orthR:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v))
      (coordinateToEuclidean (R q))=0)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ, fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    (γ:ℝ→s.carrier)(v:E3)(unit:‖v‖=1)(tan:inner ℝ v m=0)(line:∀t:ℝ,coordinateToEuclidean (s.position (γ t))=t • v):
    Tendsto (fun t=>inner ℝ m (coordinateToEuclidean (Y (γ t)))/t) atTop (𝓝 0):=by
  apply true_material_ray_with_flat_normals_has_sublinear_original_axial_conjugate s core Y R law γ v m unit line
  intro ε ep
  obtain ⟨δ,dp,B,bp,control⟩:=regular_equator_on_all_scales_gives_original_normal_and_curvature_cone s unitR orthR all ep
  filter_upwards [eventually_ge_atTop B] with t large
  have tp:0<t:=bp.trans_le large
  have mag:‖coordinateToEuclidean (s.position (γ t))‖=t:=by
    rw [line,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos tp]
  have onPlane:inner ℝ (‖coordinateToEuclidean (s.position (γ t))‖⁻¹ • coordinateToEuclidean (s.position (γ t))) m=0:=by
    rw [line,real_inner_smul_left,real_inner_smul_left,tan,mul_zero,mul_zero]
  have h:=control (γ t) (by change B≤‖coordinateToEuclidean (s.position (γ t))‖;rwa [mag])
    (by change |inner ℝ (‖coordinateToEuclidean (s.position (γ t))‖⁻¹ • coordinateToEuclidean (s.position (γ t))) m|<δ; rwa [onPlane,abs_zero])
  simpa only [dist_eq_norm,sub_neg_eq_add] using h.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_actual_central_equators_give_sublinear_conjugate_on_every_transverse_axis_ray

