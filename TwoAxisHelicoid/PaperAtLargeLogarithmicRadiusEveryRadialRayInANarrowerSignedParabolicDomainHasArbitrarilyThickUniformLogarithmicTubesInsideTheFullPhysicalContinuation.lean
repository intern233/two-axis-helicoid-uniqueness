import TwoAxisHelicoid.PaperTheUnionOfATwoSidedQuadraticAngularHornWithTheWholeDescendingExteriorQuadrantIsOpenStableUnderOneFullTurnAndContainsEveryRadialAngularContraction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem primarySignedAngularDomain_iff_signed_bound {L k τ:ℝ}(lp:0<L)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(z:ℂ):
    z∈primarySignedAngularDomain L k ↔ 4*L<z.re ∧ -(z.re^2/(80*L^2))<τ*z.im:=by
  have sign:0<z.im/k ↔ 0<τ*z.im:=by
    rcases sg with rfl|rfl
    · have kp:0<k:=one_div_pos.mp tk
      simp [div_pos_iff_of_pos_right kp]
    · have kn:k<0:=((div_pos_iff.mp tk).resolve_left (fun h=>by linarith only [h.1])).2
      simp only [neg_one_mul,Left.neg_pos_iff];constructor
      · intro q;exact ((div_pos_iff.mp q).resolve_left (fun h=>kn.asymm h.2)).1
      · intro q;exact div_pos_of_neg_of_neg q kn
  have abs:|τ*z.im|=|z.im|:=by rw [abs_mul,show |τ|=1 by rcases sg with rfl|rfl <;> norm_num,one_mul]
  constructor
  · intro zw
    refine ⟨primarySignedAngularDomain_real zw,?_⟩
    rcases zw with q|pos
    · have zy:=q.2
      change |z.im|<_ at zy
      rw [←abs,abs_lt] at zy
      exact zy.1
    · exact lt_of_le_of_lt (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))) (sign.mp pos.2)
  · rintro ⟨zr,zy⟩
    by_cases a:0<τ*z.im
    · right;exact ⟨zr,sign.mpr a⟩
    left;refine ⟨zr,?_⟩
    rw [←abs,abs_of_nonpos (le_of_not_gt a)];linarith

theorem every_fixed_width_neighborhood_of_the_entire_outgoing_radial_ray_in_a_narrower_signed_quadratic_domain_lies_in_the_full_signed_domain_above_a_uniform_log_radius {L k τ:ℝ}(lp:0<L)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(ρ:ℝ)(rp:0≤ρ):
    ∃X≥(2:ℝ),∀z:ℂ,X<z.re → -(z.re^2/(640*L^2))<τ*z.im → ∀s:ℝ,0≤s →
      closedBall (z+(s:ℂ)) ρ⊆primarySignedAngularDomain L k:=by
  let X:=max (max (4*L+ρ) (2*ρ)) (max (640*L^2*ρ+1) 2)
  refine ⟨X,(le_max_right _ _).trans (le_max_right _ _),?_⟩
  intro z large side s sp w near
  have xz:2<z.re:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt large
  have b:2*ρ<z.re:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt large
  have c:4*L+ρ<z.re:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt large
  have d:640*L^2*ρ+1<z.re:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt large
  have r:|w.re-(z.re+s)|≤ρ:=by simpa using (Complex.abs_re_le_norm (w-(z+(s:ℂ)))).trans (mem_closedBall_iff_norm.mp near)
  have i:|w.im-z.im|≤ρ:=by simpa using (Complex.abs_im_le_norm (w-(z+(s:ℂ)))).trans (mem_closedBall_iff_norm.mp near)
  have dir:τ*z.im-ρ≤τ*w.im:=by rcases sg with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> linarith only [(abs_le.mp i).1,(abs_le.mp i).2]
  apply (primarySignedAngularDomain_iff_signed_bound lp sg tk _).mpr
  refine ⟨by linarith only [(abs_le.mp r).1,c,sp],?_⟩
  have half:z.re/2≤w.re:=by linarith only [b,(abs_le.mp r).1,sp]
  have pw:(z.re/2)^2≤w.re^2:=by
    exact (sq_le_sq₀ (by linarith) (by linarith)).mpr half
  have eps:ρ≤z.re^2/(640*L^2):=by
    apply (le_div_iff₀ (by positivity : 0<640*L^2)).mpr
    nlinarith only [d,mul_nonneg (show 0≤z.re from by linarith only [xz]) (show 0≤z.re-1 from by linarith only [xz])]
  have e:z.re^2/(640*L^2)+ρ≤w.re^2/(80*L^2):=by
    apply (add_le_add le_rfl eps).trans
    field_simp
    nlinarith only [pw]
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.primarySignedAngularDomain_iff_signed_bound
#print axioms TwoAxisHelicoid.Paper.every_fixed_width_neighborhood_of_the_entire_outgoing_radial_ray_in_a_narrower_signed_quadratic_domain_lies_in_the_full_signed_domain_above_a_uniform_log_radius
