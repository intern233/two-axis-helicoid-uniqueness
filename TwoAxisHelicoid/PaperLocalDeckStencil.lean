import TwoAxisHelicoid.PaperDeckTensorDerivative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology Metric
open scoped Topology ContDiff

theorem compact_translate_locally_finite_stencil {f:ℝ→ℝ} (hs:HasCompactSupport f) (x:ℝ) :
    ∃ S:Finset ℤ,∀ᶠ y in 𝓝 x,∀ k∉S,f (y+k)=0 := by
  obtain ⟨B,bound⟩:=hs.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨N,hN⟩:=exists_nat_gt (B+|x|+2)
  refine ⟨Finset.Icc (-(N:ℤ)) N,?_⟩
  filter_upwards [ball_mem_nhds x (show (0:ℝ)<1 by norm_num)] with y hy k hk
  rw [mem_ball,Real.dist_eq,abs_lt] at hy
  by_contra nz
  have h:=mem_closedBall_zero_iff.mp (bound (subset_tsupport _ nz))
  rw [Real.norm_eq_abs,abs_le] at h
  apply hk
  apply Finset.mem_Icc.mpr
  constructor
  · have : -(N:ℝ)≤(k:ℝ):=by linarith only [hy.2,h.1,hN,le_abs_self x]
    exact_mod_cast this
  · have : (k:ℝ)≤(N:ℝ):=by linarith only [hy.1,h.2,hN,neg_le_abs x]
    exact_mod_cast this

theorem deckTensor_locally_finite_stencil {ι:Type*} [Fintype ι] (n:ℕ) [NeZero n]
    {q:ℝ→ι→ℝ} {t:ℝ} (h:∀ i,ContinuousAt (fun s=>q s i) t) :
    ∃ T:Finset (ι→ℤ),∀ᶠ s in 𝓝 t,∀ k∉T,deckTensorWeight n (q s) k=0 := by
  classical
  choose S good using fun i=>compact_translate_locally_finite_stencil (deckWindowWeight_compact n) (q t i)
  have one (i:ι) : ∀ᶠ s in 𝓝 t,∀ k∉S i,deckWindowWeight n (q s i+k)=0 := (h i).eventually (good i)
  refine ⟨Fintype.piFinset S,?_⟩
  filter_upwards [Filter.eventually_all.mpr one] with s hs k off
  obtain ⟨i,ni⟩:=not_forall.mp (mt Fintype.mem_piFinset.mpr off)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hs i (k i) ni)

/-- The cross term in the localization formula vanishes on each actual
differentiable curve of logarithm coordinates. -/
theorem deckTensorWeight_directional_orthogonal {ι:Type*} [Fintype ι] (n:ℕ) [NeZero n]
    {q:ℝ→ι→ℝ} {t:ℝ} {v:ι→ℝ} (h:∀ i,HasDerivAt (fun s=>q s i) (v i) t) :
    ∑' k:ι→ℤ, deckTensorWeight n (q t) k * deriv (fun s=>deckTensorWeight n (q s) k) t=0 := by
  classical
  let W:=fun k (s:ℝ)=>deckTensorWeight n (q s) k
  obtain ⟨T,stencil⟩:=deckTensor_locally_finite_stencil n fun i=>(h i).continuousAt
  have eq : (fun s=>∑ k∈T,W k s ^2)=ᶠ[𝓝 t] fun _=>1 := by
    filter_upwards [stencil] with s hs
    rw [←deckTensorWeight_integer_partition n (q s),tsum_eq_sum (s:=T) (fun k off=>by simp [hs k off])]
  have each (k:ι→ℤ):HasDerivAt (fun s=>W k s ^2) (2*(W k t*deriv (W k) t)) t := by
    have d := (deckTensorWeight_hasDerivAt n q v t h k).differentiableAt.hasDerivAt
    convert d.pow 2 using 1
    simp [W]
    ring
  have sum:=HasDerivAt.fun_sum (u:=T) (fun k _=>each k)
  have zero := (sum.congr_of_eventuallyEq eq.symm).deriv
  simp only [deriv_const,←Finset.mul_sum] at zero
  rw [tsum_eq_sum (s:=T)]
  · change ∑ k∈T,W k t*deriv (W k) t=0
    linarith
  · intro k off
    simp [(stencil.self_of_nhds) k off]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deckTensor_locally_finite_stencil
#print axioms TwoAxisHelicoid.Paper.deckTensorWeight_directional_orthogonal
