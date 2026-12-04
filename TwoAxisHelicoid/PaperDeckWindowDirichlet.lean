import TwoAxisHelicoid.PaperDeckSquareAverages
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Int.Interval

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology
open scoped Topology ContDiff

/-- The periodization of a continuous compactly supported density is uniformly
bounded in the base point. The number of active integer translates is bounded
on every fiber by the same integer. -/
theorem compact_real_translate_uniform_bound {f:ℝ→ℝ} (hc:Continuous f)
    (hs:HasCompactSupport f) : ∃ C:ℝ,0≤C ∧ ∀x:ℝ,∑' k:ℤ,f (x+k)≤C := by
  classical
  obtain ⟨a,ha⟩:=hc.bddAbove_range_of_hasCompactSupport hs
  obtain ⟨B,hB⟩:=hs.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨N,hN⟩:=exists_nat_gt (B+2)
  refine ⟨(2*N+1:ℕ)*(max a 0),by positivity,?_⟩
  intro x
  let m:ℤ:= -⌊x⌋
  let S:=Finset.Icc (m-N) (m+N)
  have hm : x+(m:ℝ)∈Icc 0 1:=by
    have l:=Int.floor_le x
    have r:=Int.lt_floor_add_one x
    dsimp [m];push_cast;constructor <;> linarith
  have cut (k:ℤ) (off:k∉S) : f (x+k)=0 := by
    by_contra nz
    have h:=mem_closedBall_zero_iff.mp (hB (subset_tsupport _ nz))
    rw [Real.norm_eq_abs] at h
    have d:=abs_le.mp h
    apply off
    apply Finset.mem_Icc.mpr
    constructor
    · have : (m:ℝ)-N≤(k:ℝ):=by linarith only [hm.2,d.1,hN]
      exact_mod_cast this
    · have : (k:ℝ)≤(m:ℝ)+N:=by linarith only [hm.1,d.2,hN]
      exact_mod_cast this
  have card:S.card=2*N+1:=by
    dsimp [S]
    rw [Int.card_Icc]
    omega
  rw [tsum_eq_sum cut]
  calc
    ∑ k∈S,f (x+k) ≤ ∑ _k∈S,max a 0 := Finset.sum_le_sum fun k _=>le_trans (ha ⟨x+k,rfl⟩) (le_max_left _ _)
    _ = _ := by simp [card,nsmul_eq_mul]

theorem deckWindowWeight_hasDerivAt (n:ℕ) (x:ℝ) :
    HasDerivAt (deckWindowWeight n) ((deriv deckSquareBump (x/n)/n)/Real.sqrt n) x := by
  have h: Differentiable ℝ deckSquareBump:=deckSquareBump_smooth.differentiable (by simp)
  have inner:=((hasDerivAt_id x).div_const (n:ℝ))
  convert (((h (x/n)).hasDerivAt.comp x inner).div_const (Real.sqrt n)) using 1 <;>
    first | rfl | ring

/-- Widening the window reduces its fiberwise Dirichlet energy uniformly at
rate n⁻², even when the physical logarithm coordinate has arbitrary real part. -/
theorem deckWindowWeight_integer_dirichlet :
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) [NeZero n] (x:ℝ),
      ∑' k:ℤ, (deriv (deckWindowWeight n) (x+k))^2 ≤ C/(n:ℝ)^2 := by
  let D:=fun t:ℝ=>(deriv deckSquareBump t)^2
  have dc:Continuous (deriv deckSquareBump):=(deckSquareBump_smooth.continuous_deriv (by simp))
  have dcompact:HasCompactSupport D:=
    (deckSquareBump_compact.deriv.comp_left (g:=fun u:ℝ=>u^2) (by norm_num))
  obtain ⟨C,C0,bound⟩:=compact_real_translate_uniform_bound (dc.pow 2) dcompact
  refine ⟨C,C0,?_⟩
  intro n inst x
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have sq (k:ℤ): (deriv (deckWindowWeight n) (x+k))^2=(1/(n:ℝ)^3)*D ((x+k)/n) := by
    rw [(deckWindowWeight_hasDerivAt n _).deriv]
    dsimp [D]
    rw [div_pow,div_pow, Real.sq_sqrt np.le]
    field_simp
  simp_rw [sq]
  rw [tsum_mul_left,rescaled_integer_deck_sum (f:=D) (fun t=>sq_nonneg _) (compact_real_translate_summable dcompact)]
  calc
    _ ≤ (1/(n:ℝ)^3)*∑ _i:Fin n,C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>bound ((x+i)/n)) (by positivity)
    _ = C/(n:ℝ)^2 := by simp [nsmul_eq_mul];field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_real_translate_uniform_bound
#print axioms TwoAxisHelicoid.Paper.deckWindowWeight_hasDerivAt
#print axioms TwoAxisHelicoid.Paper.deckWindowWeight_integer_dirichlet
