import TwoAxisHelicoid.FiniteGaussQuantitativeHeightCurvature
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.PaperIntrinsicContactQuadraticObstacle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- A bounded finite Gauss chart supplies genuine uniformly short physical
paths in any orthonormal frame, with constants in the original units. -/
theorem framed_bounded_gauss_disk_short_paths
    {X:ℂ→Fin 3→ℝ}{G:ℂ→ℂ}{r:ℝ}(_rp:0<r)(center:X 0=0)
    (bd:∀z∈ball (0:ℂ) r,‖G z‖≤6)
    (der:∀z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (U:E3≃ₗᵢ[ℝ]E3)(y:E3){d:ℝ}(dp:0<d){W:Set E3}
    (im:∀z∈ball (0:ℂ) r,y+d • U (coordinateToEuclidean (X z))∈W):
    ∀z∈ball (0:ℂ) r,∃(γ:unitInterval→E3)(K:ℝ≥0),LipschitzWith K γ ∧ (K:ℝ)≤20*d*r ∧
      γ 0=y ∧ γ 1=y+d • U (coordinateToEuclidean (X z)) ∧
      ‖γ 1-y‖≤20*d*r ∧ ∀t,γ t∈W:=by
  let H:=coordinateToEuclidean ∘ X
  have chord(u:ℂ)(hu:u∈ball (0:ℂ) r)(v:ℂ)(hv:v∈ball (0:ℂ) r):dist (H u) (H v)≤20*dist u v:=by
    rw [dist_eq_norm,dist_eq_norm]
    apply (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz=>(coordinateToEuclidean.hasFDerivAt.comp z (der z hz)).hasFDerivWithinAt) _ hv hu
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro q
    change ‖coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G z) 1) q)‖≤_
    rw [finite_gauss_differential_speed]
    have sq:normSq (G z)≤36:=by rw [←Complex.sq_norm];nlinarith [bd z hz,norm_nonneg (G z),sq_nonneg (6-‖G z‖),mul_nonneg (sub_nonneg.mpr (bd z hz)) (show 0≤6+‖G z‖ by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  intro z hz
  let f(t:unitInterval):ℂ:=(t:ℝ) • z
  have inn(t:unitInterval):f t∈ball (0:ℂ) r:=smul_mem_centered_ball_of_mem_unit_interval hz t.property
  let γ(t:unitInterval):=y+d • U (H (f t))
  let K:ℝ≥0:=⟨20*d*‖z‖,by positivity⟩
  have lip:LipschitzWith K γ:=LipschitzWith.of_dist_le_mul fun t u=>by
    change dist (y+d • U (H (f t))) (y+d • U (H (f u)))≤_
    rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos dp,U.dist_map]
    have dist₀:dist (f t) (f u)=dist t u*‖z‖:=by
      rw [dist_eq_norm,show f t-f u=((t:ℝ)-(u:ℝ)) • z from (sub_smul _ _ _).symm,norm_smul]
      rfl
    have bnd:=mul_le_mul_of_nonneg_left (chord (f t) (inn t) (f u) (inn u)) dp.le
    calc
      _ ≤ d*(20*dist (f t) (f u)):=bnd
      _ = _:=by rw [dist₀];change d*(20*(dist t u*‖z‖))=(20*d*‖z‖)*dist t u;ring
  have st:γ 0=y:=by simp [γ,H,f,center]
  have en:γ 1=y+d • U (coordinateToEuclidean (X z)):=by simp [γ,H,f]
  have cap:(K:ℝ)≤20*d*r:=mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (by positivity)
  refine ⟨γ,K,lip,cap,st,en,?_,fun t=>im _ (inn t)⟩
  have bnd:=lip.dist_le_mul (1:unitInterval) 0
  have sep:dist (1:unitInterval) 0=1:=by change dist (1:ℝ) 0=1;simp
  rw [sep,mul_one,st,dist_eq_norm] at bnd
  exact bnd.trans cap
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.framed_bounded_gauss_disk_short_paths
