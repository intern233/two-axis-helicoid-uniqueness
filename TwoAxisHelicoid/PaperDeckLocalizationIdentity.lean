import TwoAxisHelicoid.PaperDeckDirectionalEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology
open scoped Topology ContDiff

theorem finite_squared_partition_localization {α:Type*} (S:Finset α) (W V:α→ℝ) (a b:ℝ)
    (unit:∑ k∈S,W k^2=1) (orth:∑ k∈S,W k*V k=0) :
    ∑ k∈S,(a*W k+b*V k)^2=a^2+b^2*(∑ k∈S,V k^2) := by
  have each (k:α):(a*W k+b*V k)^2=a^2*(W k)^2+(2*a*b)*(W k*V k)+b^2*(V k)^2:=by ring
  simp only [each,Finset.sum_add_distrib,←Finset.mul_sum,unit,orth,mul_one,mul_zero,add_zero]

/-- Exact one-direction localization of the actual squared derivative,
with full product rule and no error cross term. -/
theorem deckTensorWeight_localization {ι:Type} [Fintype ι] (n:ℕ) [NeZero n]
    {q:ℝ→ι→ℝ} {t:ℝ} {v:ι→ℝ} (h:∀i,HasDerivAt (fun s=>q s i) (v i) t)
    {φ:ℝ→ℝ} {a:ℝ} (dφ:HasDerivAt φ a t) :
    ∑' k:ι→ℤ,(deriv (fun s=>φ s*deckTensorWeight n (q s) k) t)^2=
      a^2+(φ t)^2*∑' k:ι→ℤ,(deriv (fun s=>deckTensorWeight n (q s) k) t)^2 := by
  classical
  let W:=fun (k:ι→ℤ) (s:ℝ)=>deckTensorWeight n (q s) k
  let V:=fun (k:ι→ℤ)=>deriv (W k) t
  obtain ⟨T,cut⟩:=deckTensor_finite_jet_stencil n (q t)
  have vd (k:ι→ℤ):HasDerivAt (W k) (V k) t:=(deckTensorWeight_hasDerivAt n q v t h k).differentiableAt.hasDerivAt
  have voff (k:ι→ℤ) (hk:k∉T):V k=0:=by
    change deriv (W k) t=0
    rw [show deriv (W k) t=_ from (deckTensorWeight_hasDerivAt n q v t h k).deriv]
    simp [(cut k hk).2]
  have unit:∑ k∈T,W k t^2=1:=by
    rw [←deckTensorWeight_integer_partition n (q t),tsum_eq_sum (s:=T) (fun k hk=>by simp [(cut k hk).1])]
  have orth:∑ k∈T,W k t*V k=0:=by
    have H:=deckTensorWeight_directional_orthogonal n h
    rwa [tsum_eq_sum (s:=T) (fun k hk=>by simp [(cut k hk).1])] at H
  have dp (k:ι→ℤ) : deriv (fun s=>φ s*deckTensorWeight n (q s) k) t=a*W k t+φ t*V k := (dφ.mul (vd k)).deriv
  simp_rw [dp]
  rw [tsum_eq_sum (s:=T) (fun k hk=>by simp [W,(cut k hk).1,voff k hk])]
  change _=a^2+φ t^2*∑' k,V k^2
  rw [tsum_eq_sum (s:=T) (fun k hk=>by simp [voff k hk])]
  exact finite_squared_partition_localization T (fun k=>W k t) V a (φ t) unit orth

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deckTensorWeight_localization
