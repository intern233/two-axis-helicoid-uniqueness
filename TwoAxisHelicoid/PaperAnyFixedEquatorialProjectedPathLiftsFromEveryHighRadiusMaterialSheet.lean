import TwoAxisHelicoid.PaperCompactProjectionPathsLiftWithArbitrarilySmallTotalHeightError
import TwoAxisHelicoid.PaperAllOriginalComparableCylindersHaveFixedRelativeProjectionDisksOfVanishingSlope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- Lift an arbitrary prescribed compact path in the equatorial reference
annulus, from every original sheet. Every macroscopic lift has height
oscillation tending uniformly to zero relative to the physical radius. -/
theorem every_fixed_projected_equatorial_path_lifts_from_every_material_sheet_with_sublinear_height_error
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (β:C(unitInterval,E3))(tang:∀t,inner ℝ (β t) m=0)(size:∀t,1/2≤‖β t‖ ∧ ‖β t‖≤2):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B>0,∀r≥B,∀p:s.carrier,fixedNormalProjection m (X p)=r • β 0→|inner ℝ m (X p)|≤r/2→
      ∃γ:C(unitInterval,s.carrier),γ 0=p ∧ ∀t:unitInterval,fixedNormalProjection m (X (γ t))=r • β t ∧
        |inner ℝ m (X (γ t)-X p)|≤ε*r:=by
  intro X ε ep
  obtain ⟨n,np,chain⟩:=a_fixed_compact_path_has_one_uniform_number_of_height_controlled_projection_steps β (ρ:=1/32) (by norm_num)
  let stepSize:= min ε (1/4:ℝ)/((n:ℝ)+1)
  have pos:0<stepSize:=div_pos (lt_min ep (by norm_num)) (by positivity)
  have npos:0≤(n:ℝ):=by positivity
  have ns:(n:ℝ)*stepSize≤ min ε (1/4):=by
    have eq:((n:ℝ)+1)*stepSize= min ε (1/4):=by dsimp [stepSize];field_simp
    linarith only [eq,pos,show ((n:ℝ)+1)*stepSize=(n:ℝ)*stepSize+stepSize by ring]
  obtain ⟨B,bp,disks⟩:=all_large_equatorial_cylinders_have_uniform_original_projection_disks_of_arbitrarily_small_slope s N nc unit orth mu tilt stepSize pos
  refine ⟨B,bp,?_⟩
  intro r rb p start half
  have rp:0<r:=bp.trans_le rb
  let P:=fun q:s.carrier=>r⁻¹ • fixedNormalProjection m (X q)
  let h:=fun q:s.carrier=>inner ℝ m (X q)
  have restore(q:s.carrier)(v:E3)(eq:P q=v):fixedNormalProjection m (X q)=r • v:=by
    rw [←eq];dsimp [P];rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have unscale(q:s.carrier)(v:E3)(eq:fixedNormalProjection m (X q)=r • v):P q=v:=by
    dsimp [P];rw [eq,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
  have cost:(n:ℝ)*(r*stepSize)=r*((n:ℝ)*stepSize):=by ring
  have small:(n:ℝ)*(r*stepSize)≤r/4:=by
    rw [cost];calc r*((n:ℝ)*stepSize)≤r*(1/4):=mul_le_mul_of_nonneg_left (ns.trans (min_le_right _ _)) rp.le
                  _=r/4:=by ring
  have sectionAt(t:unitInterval)(q:s.carrier)(atQ:P q=β t)(bound:|h q-h p|≤(n:ℝ)*(r*stepSize)):
      ∃f:unitInterval→s.carrier,ContinuousOn f (β ⁻¹' ball (β t) (1/32)) ∧ f t=q ∧
        ∀z,dist (β z) (β t)<1/32→P (f z)=β z ∧ |h (f z)-h q|≤r*stepSize:=by
    have qeq:=restore q _ atQ
    have normEq:‖fixedNormalProjection m (X q)‖=r*‖β t‖:=by rw [qeq,norm_smul,Real.norm_of_nonneg rp.le]
    have lo:r/2≤‖fixedNormalProjection m (X q)‖:=by rw [normEq];linarith only [mul_le_mul_of_nonneg_left (size t).1 rp.le]
    have hi:‖fixedNormalProjection m (X q)‖≤2*r:=by rw [normEq,mul_comm];exact mul_le_mul_of_nonneg_right (size t).2 rp.le
    have absP:|h p|≤r/2:=half
    have absQ:|inner ℝ (X q) m|≤r:=by
      rw [real_inner_comm m (X q)]
      change |h q|≤r
      have triangle:=abs_add_le (h q-h p) (h p)
      rw [sub_add_cancel] at triangle
      linarith only [triangle,absP,bound,small,rp]
    obtain ⟨F,center,cf,dis⟩:=disks r rb q lo hi absQ
    let u:=fun z:unitInterval=>r • (β z-β t)
    have cu:Continuous u:=(β.continuous.sub continuous_const).const_smul r
    have inside(z:unitInterval)(near:dist (β z) (β t)<1/32):u z∈ball (0:E3) (r/32):=by
      rw [mem_ball_zero_iff,show u z=r • (β z-β t) from rfl,norm_smul,Real.norm_of_nonneg rp.le,←dist_eq_norm]
      linarith only [mul_lt_mul_of_pos_left near rp]
    refine ⟨F ∘ u,cf.comp cu.continuousOn (fun z hz=>inside z hz),?_,?_⟩
    · simpa only [Function.comp_apply,u,sub_self,smul_zero] using center
    intro z near
    have tz:inner ℝ (u z) m=0:=by simp only [u,real_inner_smul_left,inner_sub_left,tang,sub_zero,mul_zero]
    obtain ⟨proj,err⟩:=dis _ (inside z near) tz
    rw [map_sub,qeq] at proj
    have ext:fixedNormalProjection m (X (F (u z)))=r • β z:=by
      have add:=sub_eq_iff_eq_add.mp proj
      simpa only [u,smul_sub,sub_add_cancel] using add
    refine ⟨unscale _ _ ext,?_⟩
    change |inner ℝ m (X (F (u z)))-inner ℝ m (X q)|≤r*stepSize
    rw [←inner_sub_right]
    have d:=mem_ball_zero_iff.mp (inside z near)
    exact err.trans ((mul_le_mul_of_nonneg_left (by linarith only [d,rp] : ‖u z‖≤r) pos.le).trans_eq (mul_comm _ _))
  obtain ⟨γ,root,good⟩:=chain P h p (mul_nonneg rp.le pos.le) (unscale _ _ start) sectionAt
  refine ⟨γ,root,?_⟩
  intro t
  obtain ⟨g,b⟩:=good t
  refine ⟨restore _ _ g,?_⟩
  rw [inner_sub_right]
  apply b.trans
  rw [cost,mul_comm ε r]
  exact mul_le_mul_of_nonneg_left (ns.trans (min_le_left _ _)) rp.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_fixed_projected_equatorial_path_lifts_from_every_material_sheet_with_sublinear_height_error
