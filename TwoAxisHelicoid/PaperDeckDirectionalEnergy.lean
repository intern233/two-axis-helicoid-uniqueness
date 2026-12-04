import TwoAxisHelicoid.PaperLocalDeckStencil
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology Metric
open scoped Topology ContDiff

theorem deckTensor_finite_jet_stencil {ι:Type*} [Fintype ι] [DecidableEq ι] (n:ℕ) [NeZero n]
    (x:ι→ℝ) : ∃ T:Finset (ι→ℤ),∀ k∉T, deckTensorWeight n x k=0 ∧ ∀ i,deckTensorPartial n x k i=0 := by
  let S:=fun i=>(finite_support_on_integer_fiber (deckWindowWeight_compact n) (x i)).toFinset
  let R:=fun i=>(finite_support_on_integer_fiber (deckWindowWeight_compact n).deriv (x i)).toFinset
  refine ⟨Fintype.piFinset (fun i=>S i∪R i),?_⟩
  intro k nk
  obtain ⟨j,out⟩:=not_forall.mp (mt Fintype.mem_piFinset.mpr nk)
  have w:deckWindowWeight n (x j+k j)=0:=by
    have off:k j∉S j:=fun h=>out (Finset.mem_union_left _ h)
    simpa [S] using off
  have dw:deriv (deckWindowWeight n) (x j+k j)=0:=by
    have off:k j∉R j:=fun h=>out (Finset.mem_union_right _ h)
    simpa [R] using off
  refine ⟨Finset.prod_eq_zero (Finset.mem_univ j) w,?_⟩
  intro i
  by_cases eq:j=i
  · subst i
    simp [deckTensorPartial,dw]
  · rw [deckTensorPartial,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨eq,Finset.mem_univ j⟩) w,zero_mul]

/-- The total first-derivative energy of the actual product cutoff along any
real differentiable path goes to zero with n, with one bound for all lifts. -/
theorem deckTensor_directional_dirichlet : ∃ C:ℝ,0≤C ∧
    ∀ {ι:Type} [Fintype ι] (n:ℕ) [NeZero n] {q:ℝ→ι→ℝ} {t:ℝ} {v:ι→ℝ},
      (∀i,HasDerivAt (fun s=>q s i) (v i) t) →
      ∑' k:ι→ℤ,(deriv (fun s=>deckTensorWeight n (q s) k) t)^2 ≤
        (Fintype.card ι:ℝ)*(C/(n:ℝ)^2)*(∑ i,(v i)^2) := by
  classical
  obtain ⟨C,C0,energy⟩:=deckTensorPartial_dirichlet
  refine ⟨C,C0,?_⟩
  intro ι fi n nn q t v h
  obtain ⟨T,off⟩:=deckTensor_finite_jet_stencil n (q t)
  let D:=fun k i=>deckTensorPartial n (q t) k i
  have coord (i:ι) : ∑ k∈T,(D k i)^2≤C/(n:ℝ)^2 := by
    have e:=energy n (q t) i
    rwa [tsum_eq_sum (s:=T) (fun k hk=>by simp [(off k hk).2 i])] at e
  have part (k:ι→ℤ) : deriv (fun s=>deckTensorWeight n (q s) k) t=∑ i,D k i*v i :=
    (deckTensorWeight_hasDerivAt n q v t h k).deriv
  simp_rw [part]
  rw [tsum_eq_sum (s:=T) (fun k hk=>by simp [D,(off k hk).2])]
  let m:ℝ:=Fintype.card ι
  calc
    _ ≤ ∑ k∈T,m*∑ i,(D k i*v i)^2 := by
      apply Finset.sum_le_sum
      intro k _
      simpa [m] using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i=>D k i*v i))
    _ = m*∑ i,(∑ k∈T,(D k i)^2)*(v i)^2 := by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      simp [mul_pow]
    _ ≤ m*∑ i,(C/(n:ℝ)^2)*(v i)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [m];positivity)
      exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (coord i) (sq_nonneg _)
    _ = _ := by rw [←Finset.mul_sum,mul_assoc]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deckTensor_finite_jet_stencil
#print axioms TwoAxisHelicoid.Paper.deckTensor_directional_dirichlet
