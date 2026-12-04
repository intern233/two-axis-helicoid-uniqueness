import TwoAxisHelicoid.PaperFiniteGeodesicChordErrors
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- Compose actual tangent steps. Only the already reached part of the
prescribed straight segment needs to admit a next step. The position error
is at most quadratic, the velocity error at most linear in the step count. -/
theorem track_straight_ray_by_tangent_steps
    {M E:Type*} [PseudoMetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X:M→E) (F:M→ℂ→E) (p:M) (z:ℂ) {h B:ℝ} (zh:‖z‖=h) (bn:0≤B) (N:ℕ)
    (step:∀ (j:ℕ),j<N → ∀ q:M,dist p q≤(j:ℝ)*h →
      ‖X q-(X p+(j:ℝ) • F p z)‖≤(j:ℝ)^2*B →
      ∀ w:ℂ,‖w‖=h → ∃ (y:M) (v:ℂ),‖v‖=h ∧ dist q y≤h ∧
        ‖F y v-F q w‖≤B ∧ ‖X y-(X q+F q w)‖≤B) :
    ∃ (q:M) (v:ℂ),‖v‖=h ∧ dist p q≤(N:ℝ)*h ∧
      ‖F q v-F p z‖≤(N:ℝ)*B ∧
      ‖X q-(X p+(N:ℝ) • F p z)‖≤(N:ℝ)^2*B := by
  suffices result:∀ j:ℕ,j≤N → ∃ (q:M) (v:ℂ),‖v‖=h ∧ dist p q≤(j:ℝ)*h ∧
      ‖F q v-F p z‖≤(j:ℝ)*B ∧ ‖X q-(X p+(j:ℝ) • F p z)‖≤(j:ℝ)^2*B from result N le_rfl
  intro j
  induction j with
  | zero => intro _; exact ⟨p,z,zh,by simp,by simp,by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨q,w,wh,dq,dv,dx⟩:=ih (by omega)
    obtain ⟨y,v,vh,dy,vel,pos⟩:=step j (by omega) q dq dx w wh
    refine ⟨y,v,vh,?_,?_,?_⟩
    · push_cast
      nlinarith [dist_triangle p q y]
    · push_cast
      have id:F y v-F p z=(F y v-F q w)+(F q w-F p z):=by abel
      rw [id]
      linarith [norm_add_le (F y v-F q w) (F q w-F p z)]
    · push_cast
      have id:X y-(X p+((j:ℝ)+1) • F p z)=
          (X y-(X q+F q w))+(X q-(X p+(j:ℝ) • F p z))+(F q w-F p z):=by rw [add_smul,one_smul];abel
      rw [id]
      calc
        _≤(‖X y-(X q+F q w)‖+‖X q-(X p+(j:ℝ) • F p z)‖)+‖F q w-F p z‖:=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _≤(B+(j:ℝ)^2*B)+(j:ℝ)*B:=add_le_add (add_le_add pos dx) dv
        _≤_:=by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) bn]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.track_straight_ray_by_tangent_steps
