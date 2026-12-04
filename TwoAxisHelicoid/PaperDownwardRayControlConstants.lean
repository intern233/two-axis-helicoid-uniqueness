import TwoAxisHelicoid.PaperTiltedPlaneAvoidingRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- Choose dimensionless constants once for all starting radii and planes.
The clearance is more than eight step lengths even before rescaling. -/
theorem downward_ray_step_constants {c η:ℝ} (cp:0<c) (ep:0<η) :
    ∃ (N:ℕ) (d K L a:ℝ),0<N ∧ 0<d ∧ 0<K ∧ 0<a ∧ a≤1 ∧
      (N:ℝ)*d=L ∧ 6≤L*η ∧ 8*d≤a ∧
      a+d+(N:ℝ)^2*(K*d^2)≤c ∧ d+(N:ℝ)^2*(K*d^2)≤1 ∧
      (N:ℝ)^2*(K*d^2)≤1/4 := by
  let m:=min c 1
  have mp:0<m:=lt_min cp zero_lt_one
  have mc:m≤c:=min_le_left _ _
  have m1:m≤1:=min_le_right _ _
  let L:=6/η
  have lp:0<L:=div_pos (by norm_num) ep
  have amt:L*η=6:=div_mul_cancel₀ 6 ep.ne'
  obtain ⟨N,nl⟩:=exists_nat_gt (64*L/m)
  have nr:0<(N:ℝ):=(div_pos (by positivity) mp).trans nl
  let d:=L/N
  let K:=m/(8*L^2)
  have dp:0<d:=div_pos lp nr
  have kp:0<K:=div_pos mp (by positivity)
  have nd:(N:ℝ)*d=L:=by dsimp [d];field_simp
  have small:64*d≤m:=by
    have h:64*L<(N:ℝ)*m:=(div_lt_iff₀ mp).mp nl
    have h':d*64≤m:=by dsimp [d];rw [div_mul_eq_mul_div,div_le_iff₀ nr];linarith
    linarith
  have err:(N:ℝ)^2*(K*d^2)=m/8:=by
    rw [show (N:ℝ)^2*(K*d^2)=K*((N:ℝ)*d)^2 by ring,nd]
    dsimp [K];field_simp
  refine ⟨N,d,K,L,m/2,by exact_mod_cast nr,dp,kp,half_pos mp,by linarith,nd,amt.ge,by linarith,?_,?_,?_⟩
  all_goals rw [err];linarith

theorem rescale_framespace_ray {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:ℂ→ₗᵢ[ℝ]E) (p b:E) {r:ℝ} (rp:0<r) (d k:ℝ) (v:ℂ) :
    p+k • F ((d*r) • v)-b=r • (r⁻¹ • (p-b)+(k*d) • F v) := by
  rw [smul_add,smul_smul,mul_inv_cancel₀ rp.ne',one_smul,F.map_smul,smul_smul,smul_smul]
  rw [show k*(d*r)=r*(k*d) by ring]
  abel

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.downward_ray_step_constants
#print axioms TwoAxisHelicoid.Paper.rescale_framespace_ray
