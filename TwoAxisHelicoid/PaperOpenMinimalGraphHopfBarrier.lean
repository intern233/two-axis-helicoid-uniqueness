import TwoAxisHelicoid.PaperLinearDiskGraphComparison
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff NNReal

theorem diskGraphEllipticOperator_scalar (p q a b σ : ℝ) {w : ℂ → ℝ} {z : ℂ} (sw : ContDiffAt ℝ 2 w z) :
    diskGraphEllipticOperator p q a b (fun t => σ*w t) z = σ*diskGraphEllipticOperator p q a b w z := by
  have l := diskGraphEllipticOperator_sub_multiple p q a b (-σ) (f:=fun _ => (0:ℝ)) (z:=z) contDiffAt_const sw
  have zero : diskGraphEllipticOperator p q a b (fun _ => 0) z=0 := by simp [diskGraphEllipticOperator]
  simpa only [neg_mul,zero_sub,neg_neg,zero] using l

/-- The boundary comparison is derived from the two classical graph
equations. Only the central graph needs a uniform second-derivative bound. -/
theorem one_sided_open_minimal_graphs_dominate_radial_barrier
    {c : ℂ} {r A : ℝ} (hr : 0<r) (hA : 0≤A) (u v : ℂ → ℝ) (σ : ℝ) {C : ℝ≥0}
    (lip : LipschitzOnWith C (fun z => σ*(u z-v z)) (ball c r))
    (pos : ∀ z∈ball c r, 0<σ*(u z-v z))
    (data : ∀ z∈ball c r, ContDiffAt ℝ 2 u z ∧ ContDiffAt ℝ 2 v z ∧
      MinimalGraphEquation u z ∧ MinimalGraphEquation v z ∧ ‖fderiv ℝ u z‖≤A ∧
      ‖fderiv ℝ v z‖≤A ∧ ‖fderiv ℝ (fderiv ℝ v) z‖≤A) :
    ∃ k t : ℝ, 0 < k ∧ 0 < t ∧ ∀ z ∈ ball c r, r/2 ≤ dist z c →
      t*planarRadialBarrier c k r z ≤ σ*(u z-v z) := by
  let K:=2+2*A^2+8*A^2*r
  have posK : 0≤K := by dsimp [K];positivity
  apply open_disk_graph_elliptic_barrier_comparison hr posK _ lip pos
  intro z inz _
  obtain ⟨su,sv,mu,mv,gu,gv,hv⟩ := data z inz
  let p := fderiv ℝ u z 1
  let q := fderiv ℝ u z I
  let t := fderiv ℝ v z 1
  let w := fderiv ℝ v z I
  let H := fderiv ℝ (fderiv ℝ v) z
  let a := (p+t)*H I I-(q+w)*H 1 I
  let b := (q+w)*H 1 1-(p+t)*H 1 I
  have bound {F:ℂ→L[ℝ]ℝ} (h : ‖F‖≤A) {x:ℂ} (ux:‖x‖=1) : |F x|≤A := by
    exact ((F.le_opNorm x).trans_eq (by rw [ux,mul_one])).trans h
  have form {x y:ℂ} (ux:‖x‖=1) (uy:‖y‖=1) : |H x y|≤A :=
    bound (((H.le_opNorm x).trans_eq (by rw [ux,mul_one])).trans hv) uy
  have pb : |p|≤A := bound gu norm_one
  have qb : |q|≤A := bound gu norm_I
  have tb : |t|≤A := bound gv norm_one
  have wb : |w|≤A := bound gv norm_I
  have ab {e f h j h₁ h₂ : ℝ} (be : |e|≤A) (bf : |f|≤A) (bh : |h|≤A) (bj : |j|≤A)
      (b1 : |h₁|≤A) (b2 : |h₂|≤A) : |(e+f)*h₁-(h+j)*h₂| ≤ 4*A^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have b3 := mul_le_mul ((abs_add_le _ _).trans (add_le_add be bf)) b1 (abs_nonneg _) (add_nonneg hA hA)
    have b4 := mul_le_mul ((abs_add_le _ _).trans (add_le_add bh bj)) b2 (abs_nonneg _) (add_nonneg hA hA)
    linarith only [b3,b4]
  have ba : |a|≤4*A^2 := ab pb tb qb wb (form norm_I norm_I) (form norm_one norm_I)
  have bb : |b|≤4*A^2 := ab qb wb pb tb (form norm_one norm_one) (form norm_one norm_I)
  refine ⟨contDiffAt_const.mul (su.sub sv),p,q,a,b,?_,?_⟩
  · have pp := (sq_le_sq₀ (abs_nonneg p) hA).mpr pb
    have qq := (sq_le_sq₀ (abs_nonneg q) hA).mpr qb
    rw [sq_abs] at pp qq
    dsimp only [K]
    linarith only [pp,qq,mul_le_mul_of_nonneg_right ba hr.le,mul_le_mul_of_nonneg_right bb hr.le]
  · rw [diskGraphEllipticOperator_scalar _ _ _ _ _ (su.sub sv)]
    have e : diskGraphEllipticOperator p q a b (fun z=>u z-v z) z=0 := minimal_graph_separation_equation su sv mu mv
    rw [e,mul_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_sided_open_minimal_graphs_dominate_radial_barrier
