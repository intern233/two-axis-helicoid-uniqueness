import TwoAxisHelicoid.PaperFramedGaussPhysicalRadialPath

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- The physical quadratic obstacle gives an explicit curvature bound on
every actual finite Gauss chart centered at the marked point, in an
orthonormal frame whose downward vertical direction is the conical normal. -/
theorem conical_contact_actual_gauss_curvature
    {W:Set E3}{m y:E3}{κ slope:ℝ}(yp:0<‖y‖)(unit:‖m‖=1)(kp:0≤κ)(k1:κ<1)(lp:0<slope)
    (support:∀(γ:unitInterval→E3)(K:ℝ≥0),LipschitzWith K γ → γ 0=y → ‖γ 1‖≤1 →
      (∀t,γ t∈W) → inner ℝ (γ 1-y) (m-(κ/‖y‖) • y)≤4*(K:ℝ)/slope + κ*‖γ 1-y‖^2/(2*‖y‖))
    {X:ℂ→Fin 3→ℝ}{G:ℂ→ℂ}{r d:ℝ}(rp:0<r)(dp:0<d)(room:‖y‖+20*d*r≤1)
    (center:X 0=0)(an:AnalyticOnNhd ℂ G (ball 0 r))(bd:∀z∈ball (0:ℂ) r,‖G z‖≤6)
    (der:∀z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (U:E3≃ₗᵢ[ℝ]E3)(frame:∀v:Fin 3→ℝ,inner ℝ (U (coordinateToEuclidean v)) (m-(κ/‖y‖) • y)=
      -‖m-(κ/‖y‖) • y‖*v 2)
    (im:∀z∈ball (0:ℂ) r,y+d • U (coordinateToEuclidean (X z))∈W):
    chartCurvatureScale X 0 ≤ 768*((80*r/slope + 200*κ*r^2*(d/‖y‖))/(1-κ))/r^2:=by
  let w:=m-(κ/‖y‖) • y
  have wn:1-κ≤‖w‖:=by
    have n:‖(κ/‖y‖) • y‖=κ:=by
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg kp yp.le),div_mul_cancel₀ _ yp.ne']
    simpa only [w,unit,n] using norm_sub_norm_le m ((κ/‖y‖) • y)
  have wp:0<‖w‖:= (sub_pos.mpr k1).trans_le wn
  let E:=80*r/slope+200*κ*r^2*(d/‖y‖)
  have ep:0<E:=by dsimp [E];positivity
  let h:=E/(1-κ)
  have hp:0<h:=div_pos ep (sub_pos.mpr k1)
  have low(z:ℂ)(hz:z∈ball (0:ℂ) r): -(X z 2)≤h:=by
    obtain ⟨γ,K,lip,stp,start,en,close,inside⟩:=framed_bounded_gauss_disk_short_paths rp center bd der U y dp im z hz
    have short:‖γ 1‖≤1:=by linarith [norm_sub_norm_le (γ 1) y]
    have eq:γ 1-y=d • U (coordinateToEuclidean (X z)):=by rw [en,add_sub_cancel_left]
    have b:=support γ K lip start short inside
    change inner ℝ (γ 1-y) w≤_ at b
    rw [eq,real_inner_smul_left,frame] at b
    have cost:4*(K:ℝ)/slope≤4*(20*d*r)/slope:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left stp (by norm_num)) lp.le
    have err:κ*‖γ 1-y‖^2/(2*‖y‖)≤κ*(20*d*r)^2/(2*‖y‖):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) close 2) kp) (by positivity)
    rw [←eq] at b
    have bd₀:=b.trans (add_le_add cost err)
    have res:‖w‖*(-X z 2)≤E:=by
      apply le_of_mul_le_mul_left (a:=d) _ dp
      calc
        _ = d*(-‖w‖*X z 2):=by ring
        _ ≤ _:=bd₀
        _ = d*E:=by dsimp [E];ring
    exact ((le_div_iff₀ wp).mpr (by simpa only [mul_comm] using res)).trans
      (div_le_div_of_nonneg_left ep.le (sub_pos.mpr k1) wn)
  have cur:=finite_gauss_positive_height_curvature (h:=2*h) rp an der (fun z hz=>by linarith [low z hz])
  rw [center,Pi.zero_apply,zero_add] at cur
  change chartCurvatureScale X 0≤768*h/r^2
  exact cur.trans_eq (by ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conical_contact_actual_gauss_curvature
