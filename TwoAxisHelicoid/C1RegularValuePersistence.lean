import TwoAxisHelicoid.C1SubmersionPersistence

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Topology
open scoped Topology ContDiff NNReal

/-- Surjectivity of bounded linear operators is stable under the
quantitative perturbation supplied by a bounded right inverse. -/
theorem surjective_operator_of_small_perturbation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F) (R : A.NonlinearRightInverse)
    (small : ‖B-A‖<(R.nnnorm:ℝ)⁻¹) : Function.Surjective B := by
  have approx : ApproximatesLinearOn B A univ ‖B-A‖₊ := by
    intro x _ y _
    have eq : B x-B y-A (x-y)=(B-A) (x-y) := by
      simp only [map_sub,_root_.sub_apply]
      abel
    rw [eq]
    exact (B-A).le_opNorm (x-y)
  have surj := approx.surjOn_closedBall_of_nonlinearRightInverse R
    (by norm_num : (0:ℝ)≤1) (subset_univ (closedBall (0:E) 1))
  apply (closedBall_subset_range_iff_surjective (B 0)
    (mul_pos (sub_pos.mpr small) zero_lt_one)).mp
  intro y hy
  obtain ⟨x,_,eq⟩ := surj hy
  exact ⟨x,eq⟩

/-- The set of surjective bounded linear maps between Banach spaces is
open in its actual operator norm. -/
theorem isOpen_surjective_operators
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    IsOpen {A : E →L[ℝ] F | Function.Surjective A} := by
  rw [Metric.isOpen_iff]
  intro A onto
  obtain ⟨R,Rp⟩ := A.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have pos : 0<(R.nnnorm:ℝ) := Rp
  refine ⟨(R.nnnorm:ℝ)⁻¹,inv_pos.mpr pos,?_⟩
  intro B hB
  exact surjective_operator_of_small_perturbation A B R (by simpa [dist_eq_norm] using hB)

/-- The persisting preimage may be chosen to remain a regular point.
Thus transverse intersections persist under actual C1 limits, without
introducing a continuous auxiliary family parameter. -/
theorem c1_regular_value_persists
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} {f : E → F} {g : ι → E → F} {a : E} {U W : Set E}
    (openU : IsOpen U) (aU : a∈U) (aW : W∈𝓝 a)
    (smooth : ContDiffAt ℝ 1 f a)
    (onto : Function.Surjective (fderiv ℝ f a))
    (differentiable : ∀ᶠ i in l, ∀ x∈U, DifferentiableAt ℝ (g i) x)
    (value : Tendsto (fun i => g i a) l (𝓝 (f a)))
    (derivative : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (g i)) (fderiv ℝ f) l U) :
    ∀ᶠ i in l, ∃ x∈W, g i x=f a ∧ Function.Surjective (fderiv ℝ (g i) x) := by
  obtain ⟨ε,εp,εball⟩ := Metric.mem_nhds_iff.mp (isOpen_surjective_operators.mem_nhds onto)
  have cont : ContinuousAt (fderiv ℝ f) a :=
    (smooth.fderiv_right (m:=0) (by simp)).continuousAt
  let V := (fderiv ℝ f) ⁻¹' ball (fderiv ℝ f a) (ε/2)
  have aV : V∈𝓝 a := cont.preimage_mem_nhds (ball_mem_nhds _ (half_pos εp))
  obtain ⟨D,aD,near⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp derivative (ε/2) (half_pos εp) a aU
  rw [openU.nhdsWithin_eq aU] at aD
  have pers := c1_submersion_value_persists openU aU (inter_mem aW (inter_mem aV aD))
    smooth onto differentiable value derivative
  filter_upwards [pers,near] with i hit bound
  obtain ⟨x,⟨xW,xV,xD⟩,eq⟩ := hit
  refine ⟨x,xW,eq,εball ?_⟩
  have one := bound x xD
  have two : dist (fderiv ℝ f x) (fderiv ℝ f a)<ε/2 := xV
  have triangle := dist_triangle (fderiv ℝ (g i) x) (fderiv ℝ f x) (fderiv ℝ f a)
  rw [dist_comm (fderiv ℝ f x) (fderiv ℝ (g i) x)] at one
  exact mem_ball.mpr (by linarith)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.surjective_operator_of_small_perturbation
#print axioms TwoAxisHelicoid.isOpen_surjective_operators
#print axioms TwoAxisHelicoid.c1_regular_value_persists
