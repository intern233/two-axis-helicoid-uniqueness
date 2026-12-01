import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.UniformConvergence

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Topology
open scoped Topology ContDiff NNReal

/-- A regular value at a fixed point persists under local C1 convergence,
for an arbitrary filter of approximating maps. Only the limiting
differential needs to be onto; the domain may have larger dimension. -/
theorem c1_submersion_value_persists
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} {f : E → F} {g : ι → E → F} {a : E} {U W : Set E}
    (openU : IsOpen U) (aU : a∈U) (aW : W∈𝓝 a)
    (smooth : ContDiffAt ℝ 1 f a)
    (onto : Function.Surjective (fderiv ℝ f a))
    (differentiable : ∀ᶠ i in l, ∀ x∈U, DifferentiableAt ℝ (g i) x)
    (value : Tendsto (fun i => g i a) l (𝓝 (f a)))
    (derivative : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (g i)) (fderiv ℝ f) l U) :
    ∀ᶠ i in l, f a∈g i '' W := by
  let A := fderiv ℝ f a
  obtain ⟨R,Rp⟩ := A.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let c : ℝ≥0 := R.nnnorm⁻¹/2
  have cp : 0<(c:ℝ) := by dsimp [c]; positivity
  have csmall : (c:ℝ)<(R.nnnorm:ℝ)⁻¹ := by
    have pos : 0<(R.nnnorm:ℝ) := Rp
    dsimp [c]
    exact half_lt_self (inv_pos.mpr pos)
  have cont : ContinuousAt (fderiv ℝ f) a :=
    (smooth.fderiv_right (m:=0) (by simp)).continuousAt
  have close : {x:E | ‖fderiv ℝ f x-A‖<(c:ℝ)/2}∈𝓝 a := by
    have h := cont.preimage_mem_nhds (Metric.ball_mem_nhds A (half_pos cp))
    simpa only [Metric.ball,Set.preimage_ofPred_eq,dist_eq_norm] using h
  obtain ⟨V,Vnhds,conv⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp derivative
    ((c:ℝ)/2) (half_pos cp) a aU
  rw [openU.nhdsWithin_eq aU] at Vnhds
  obtain ⟨r,rp,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (openU.mem_nhds aU) aW) (inter_mem close Vnhds))
  have targetp : 0<((R.nnnorm:ℝ)⁻¹-c)*r := mul_pos (sub_pos.mpr csmall) rp
  have valueNear : ∀ᶠ i in l,dist (g i a) (f a)<((R.nnnorm:ℝ)⁻¹-c)*r :=
    (Metric.tendsto_nhds.mp value) _ targetp
  filter_upwards [differentiable,conv,valueNear] with i hi hc hv
  have approx : ApproximatesLinearOn (g i) A (closedBall a r) c := by
    have hd (x:E) (hx:x∈closedBall a r) : HasFDerivAt (fun y => g i y-A y)
        (fderiv ℝ (g i) x-A) x := (hi x (subset hx).1.1).hasFDerivAt.sub A.hasFDerivAt
    have bound (x:E) (hx:x∈closedBall a r) : ‖fderiv ℝ (g i) x-A‖≤(c:ℝ) := by
      have first := hc x (subset hx).2.2
      rw [dist_eq_norm,norm_sub_rev] at first
      have second : ‖fderiv ℝ f x-A‖<(c:ℝ)/2 := (subset hx).2.1
      have tri := dist_triangle (fderiv ℝ (g i) x) (fderiv ℝ f x) A
      simp only [dist_eq_norm] at tri
      linarith
    intro x hx y hy
    have mvt := (convex_closedBall a r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz).hasFDerivWithinAt) bound hy hx
    have algebra : (g i x-A x)-(g i y-A y)=g i x-g i y-A (x-y) := by
      rw [map_sub]; abel
    simpa only [algebra] using mvt
  obtain ⟨x,hx,eq⟩ := approx.surjOn_closedBall_of_nonlinearRightInverse R rp.le (fun _ h => h)
    (by rw [mem_closedBall,dist_comm]; exact hv.le : f a∈closedBall (g i a) (((R.nnnorm:ℝ)⁻¹-c)*r))
  exact ⟨x,(subset hx).1.2,eq⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.c1_submersion_value_persists
