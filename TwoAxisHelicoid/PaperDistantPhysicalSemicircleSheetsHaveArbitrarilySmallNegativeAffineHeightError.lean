import TwoAxisHelicoid.PaperTheProjectedSemicircleControlsHeightErrorsAtBothEdges
import TwoAxisHelicoid.PaperSharpCenteredPhysicalSlopeBoundsControlAllPairsOfPointsOnALiftedPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- Uniform physical flatness, the actual projected circle, and the sign of
the two radial edges give an asymptotically arbitrarily sharp affine barrier
for the signed height on every outer cross-section of the *same* material sheet. -/
theorem genuine_semicircular_sheets_with_nonnegative_edges_have_arbitrarily_sharp_outer_affine_barriers
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (P:E3→L[ℝ]ℂ)(piso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (h:E3→L[ℝ]ℝ)(habs:∀v,|h v|=|inner ℝ m v|):
    let X:=coordinateToEuclidean ∘ s.position
    ∀δ:ℝ,0<δ→∃B:ℝ,0<B ∧ ∀r:ℝ,r≥B→∀G:C(unitInterval,s.carrier),
      (∀t:unitInterval,P (X (G t))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧ |inner ℝ m (X (G t))|≤r)→
      0≤h (X (G 0))→0≤h (X (G 1))→∀t:unitInterval,0≤h (X (G t))+δ*(P (X (G t))).im:=by
  intro X δ dp
  obtain ⟨B,bp,bounds⟩:=physical_heights_on_lifted_equatorial_paths_have_arbitrarily_small_lipschitz_slope s N nc unit orth mu tilt (δ/Real.pi) (div_pos dp Real.pi_pos)
  refine ⟨B,bp,?_⟩
  intro r rb G proj lo hi t
  have rp:0<r:=bp.trans_le rb
  have cyl(a:unitInterval):r/2≤‖fixedNormalProjection m (X (G a))‖ ∧ ‖fixedNormalProjection m (X (G a))‖≤2*r ∧ |inner ℝ m (X (G a))|≤r:=by
    rw [piso,(proj a).1,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact ⟨by linarith,by linarith,(proj a).2⟩
  have planar(a b:unitInterval):‖fixedNormalProjection m (X (G a)-X (G b))‖≤(r*Real.pi)*dist a b:=by
    rw [piso,map_sub,(proj a).1,(proj b).1]
    exact the_physical_semicircle_has_lipschitz_parametrization r rp.le a b
  have speed(a b:unitInterval):|h (X (G a))-h (X (G b))|≤(δ*r)*dist a b:=by
    rw [←map_sub,habs]
    have raw:=bounds r rb G (r*Real.pi) cyl planar a b
    rwa [show δ/Real.pi*(r*Real.pi)=δ*r by field_simp] at raw
  have result:=semicircle_edge_sign_and_angular_speed_give_a_linear_height_barrier (fun u=>h (X (G u))) rp.le dp.le lo hi speed t
  rw [(proj t).1]
  simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im] using result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_semicircular_sheets_with_nonnegative_edges_have_arbitrarily_sharp_outer_affine_barriers
