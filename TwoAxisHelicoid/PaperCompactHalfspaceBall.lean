import TwoAxisHelicoid.PaperHalfspacePhysicalCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A compact subset of a strict spatial halfspace lies in the interior
of a Euclidean ball which itself, including its boundary, stays in the
same strict halfspace. -/
theorem compact_subset_open_halfspace_in_ball_with_closed_ball_inside
    {K:Set E3} (compact:IsCompact K) (n:E3) (unit:‖n‖=1)
    (positive:∀ x∈K,0<⟪x,n⟫):
    ∃ (c:E3) (r:ℝ),0<r ∧ K⊆ball c r ∧ closedBall c r⊆{v:E3|0<⟪v,n⟫} :=by
  have make (d B:ℝ) (dp:0<d) (nonneg:0≤B) (floor:∀ x∈K,d≤⟪x,n⟫) (bound:∀ x∈K,‖x‖≤B) :
      ∃ (c:E3) (r:ℝ),0<r ∧ K⊆ball c r ∧ closedBall c r⊆{v:E3|0<⟪v,n⟫}:=by
    let t:=B^2/d+d+1
    let r:=t-d/2
    have t0:0<t:=by dsimp [t];positivity
    have rp:0<r:=by dsimp [r,t];linarith [div_nonneg (sq_nonneg B) dp.le]
    have nrm:‖t • n‖=t:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos t0,unit,mul_one]
    have i0:⟪t • n,n⟫=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
    have prod:t*d=B^2+d^2+d:=by dsimp [t];ring_nf;field_simp
    refine ⟨t • n,r,rp,?_,?_⟩
    · intro x hx
      rw [mem_ball,dist_eq_norm]
      apply (sq_lt_sq₀ (norm_nonneg _) rp.le).mp
      rw [norm_sub_sq_real,real_inner_smul_right,nrm]
      have norm:‖x‖^2≤B^2:=sq_le_sq' ((neg_nonpos.mpr nonneg).trans (norm_nonneg _)) (bound x hx)
      have hr:=mul_le_mul_of_nonneg_left (floor x hx) t0.le
      dsimp only [r]
      nlinarith [sq_nonneg d]
    · intro y hy
      have diff:‖t • n-y‖≤r:=by simpa only [←dist_eq_norm,dist_comm (t • n) y] using (mem_closedBall.mp hy)
      have inner:=real_inner_le_norm (t • n-y) n
      rw [inner_sub_left,i0,unit,mul_one] at inner
      change 0<⟪y,n⟫
      dsimp only [r] at diff
      linarith
  by_cases ne:K.Nonempty
  · have cont:Continuous (fun x:E3=>⟪x,n⟫):=continuous_id.inner continuous_const
    obtain ⟨p,hp,least⟩:=compact.exists_isMinOn ne cont.continuousOn
    obtain ⟨B,b⟩:=compact.exists_bound_of_continuousOn (continuous_id (X:=E3)).continuousOn
    exact make ⟪p,n⟫ B (positive p hp) ((norm_nonneg p).trans (b p hp)) (fun _ hx=>least hx) b
  · exact make 1 0 zero_lt_one le_rfl (fun x hx=>(ne ⟨x,hx⟩).elim) (fun x hx=>(ne ⟨x,hx⟩).elim)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_subset_open_halfspace_in_ball_with_closed_ball_inside
