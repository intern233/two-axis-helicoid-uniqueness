import TwoAxisHelicoid.PaperPhysicalThinEnergyBallBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Topology Manifold InnerProductSpace Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The gradient is measured in the actual original immersion. Its
physical speed is bounded inversely by distance to zero. -/
theorem PaperSurface.physical_speed_of_log_radius_gradient_at_most_two_div_radius
    (s:PaperSurface)(p:s.carrier){R:ℝ}(rp:0<R)
    (far:R≤‖coordinateToEuclidean (s.position p)‖):
    let X:=coordinateToEuclidean ∘ s.position
    let v:=gradFun (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric s.physicalLogRadius p
    let u:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v
    ‖u‖≤2/R:=by
  intro X v result
  let q:=X p
  let u:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v
  have den:0<1+‖q‖^2:=by positivity
  let F:=fun x:E3=>Real.log (1+inner ℝ x x)
  have df:HasFDerivAt F ((1+‖q‖^2)⁻¹ • ((2:ℝ) • innerSL ℝ q)) q:=by
    have db:HasFDerivAt (fun x:E3=>1+inner ℝ x x) ((2:ℝ) • innerSL ℝ q) q:=by
      have idd:=hasFDerivAt_id (𝕜:=ℝ) q
      apply ((idd.inner ℝ idd).const_add (1:ℝ)).congr_fderiv
      ext w
      change inner ℝ q w+inner ℝ w q=2*inner ℝ q w
      rw [real_inner_comm w q]
      ring
    rw [←real_inner_self_eq_norm_sq] at den ⊢
    exact (Real.hasDerivAt_log den.ne').comp_hasFDerivAt q db
  have chain:=df.hasMFDerivAt.comp p ((s.physical_position_smooth_immersion.1.mdifferentiable (by simp) p).hasMFDerivAt)
  have eqh:F ∘ X=s.physicalLogRadius:=by funext y;simp [F,X,PaperSurface.physicalLogRadius]
  have e:=inner_gradFun (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric s.physicalLogRadius p v
  change inner ℝ u u=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) s.physicalLogRadius p v at e
  rw [←eqh,chain.mfderiv,real_inner_self_eq_norm_sq] at e
  change ‖u‖^2=(1+‖q‖^2)⁻¹*(2*inner ℝ q u) at e
  have bd:‖u‖^2≤(1+‖q‖^2)⁻¹*(2*(‖q‖*‖u‖)):=e.le.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (real_inner_le_norm q u) (by norm_num)) (inv_nonneg.mpr den.le))
  by_cases zero:u=0
  · change ‖u‖≤2/R
    rw [zero,norm_zero];positivity
  have up:=norm_pos_iff.mpr zero
  have s1:‖u‖≤(1+‖q‖^2)⁻¹*(2*‖q‖):=(le_of_mul_le_mul_right (by nlinarith only [bd]) up)
  change ‖u‖≤2/R
  apply s1.trans
  rw [←div_eq_inv_mul,div_le_div_iff₀ den rp]
  change R≤‖q‖ at far
  nlinarith only [mul_le_mul_of_nonneg_left far (norm_nonneg q)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.physical_speed_of_log_radius_gradient_at_most_two_div_radius
