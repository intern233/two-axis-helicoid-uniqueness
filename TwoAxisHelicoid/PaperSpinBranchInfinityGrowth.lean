import TwoAxisHelicoid.PaperSpinBranchInfinityChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology

/-- Pole orders at the true ramification point at infinity force the
deck-odd entire coefficient to vanish there, and bound the degree of the
deck-even polynomial. -/
theorem spinBranchTraces_at_infinity {S D : Finset ℂ} {s : ℂ→ℂ→ℂ} {g : ℕ}
    (size : S.card=2*g+1) (small : D.card≤g) (sec : SpinBranchInfinitySection S D g s) :
    let N := (g+1-D.card)/2
    Tendsto (fun z=>spinBranchTraceEven S s z/z^N) (cocompact ℂ) (𝓝 0) ∧
    Tendsto (spinBranchTraceOdd S D s) (cocompact ℂ) (𝓝 0) := by
  intro N
  obtain ⟨h,holo,germ⟩ := sec
  let U := spinBranchInfinityUnit S
  let t := spinBranchInfinityParam S g
  let m := D.card
  let eps : ℂ := (-1:ℂ)^(m+1)/(-1:ℂ)^g
  let a := m+1+2*N-g
  let b := g+2-m
  have dimension : N=(g+1-m)/2 := rfl
  have msmall : m≤g := small
  have ga : m+1+2*N=a+g := by dsimp [a]; omega
  have gb : m+1+(2*g+1)=b+g+2*m := by dsimp [b]; omega
  have apos : 0<a := by dsimp [a]; omega
  have bpos : 0<b := by dsimp [b]; omega
  have go : Tendsto (fun w : ℂ=>w) (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := tendsto_id.mono_right nhdsWithin_le_nhds
  have negw : Tendsto (fun w : ℂ=> -w) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [neg_zero] using go.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w nw
    exact neg_ne_zero.mpr nw
  have hs : Tendsto h (𝓝[≠] (0:ℂ)) (𝓝 (h 0)) := holo.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hn := tendsto_const_nhds (x:=eps) |>.mul (hs.comp negw)
  have ul : Tendsto U (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    change Tendsto (spinBranchInfinityUnit S) (𝓝[≠] (0:ℂ)) (𝓝 1)
    exact (spinBranchInfinityUnit_at_zero S) ▸ ((spinBranchInfinityUnit_regular S).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have pl : Tendsto (fun w : ℂ=>spinBranchReciprocal D (w^2)) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have lim := (spinBranchReciprocal_analytic D ((0:ℂ)^2)).continuousAt.tendsto.comp (go.pow 2)
    have ep : spinBranchReciprocal D ((0:ℂ)^2)=1 := by norm_num [spinBranchReciprocal_zero]
    rw [ep] at lim
    exact lim
  have identity : ∀ᶠ w in 𝓝[≠] (0:ℂ),
      spinBranchTraceEven S s (t w).1/(t w).1^N=w^a*((h w+eps*h (-w))/2) ∧
      spinBranchTraceOdd S D s (t w).1=w^b*((h w-eps*h (-w))*spinBranchReciprocal D (w^2)/(2*U w)) := by
    filter_upwards [germ,negw.eventually germ,self_mem_nhdsWithin,ul.eventually_ne (by norm_num : (1:ℂ)≠0)] with w hw nhw nz un
    have nw : w≠0 := nz
    have sw : s (t w).1 (t w).2=w^(m+1)/w^g*h w := by
      change s (t w).1 (t w).2*w^g=w^(m+1)*h w at hw
      field_simp [pow_ne_zero g nw]
      linear_combination hw
    have sn : s (t w).1 (-(t w).2)=w^(m+1)/w^g*(eps*h (-w)) := by
      rw [spinBranchInfinityParam_neg] at nhw
      change s (t w).1 (-(t w).2)*(-w)^g=(-w)^(m+1)*h (-w) at nhw
      rw [show -w=(-1:ℂ)*w by ring,mul_pow,mul_pow] at nhw
      simp only [neg_one_mul] at nhw
      dsimp only [eps]
      field_simp [pow_ne_zero g nw]
      linear_combination nhw
    obtain ⟨even,odd⟩ := spinBranchTraces_on_sheet D s (t w).1 (t w).2 (spinBranchInfinityParam_curve S g size w nw)
    rw [sw,sn] at even odd
    have ea : w^(m+1)*w^(2*N)=w^a*w^g := by rw [←pow_add,←pow_add,ga]
    have eb : w^(m+1)*w^(2*g+1)=w^b*w^g*w^(2*m) := by rw [←pow_add,←pow_add,←pow_add,gb]
    constructor
    · rw [even]
      change (w^(m+1)/w^g*h w+w^(m+1)/w^g*(eps*h (-w)))/2/((w^2)⁻¹)^N=_
      rw [inv_pow,←pow_mul,div_inv_eq_mul,←mul_add]
      calc
        _ = (w^(m+1)*w^(2*N)/w^g)*((h w+eps*h (-w))/2) := by ring
        _ = _ := by rw [ea,mul_div_cancel_right₀ _ (pow_ne_zero g nw)]
    · rw [odd,←mul_sub]
      change (w^(m+1)/w^g*(h w-eps*h (-w)))*spinBranchPolynomial D (w^2)⁻¹/(2*(U w/w^(2*g+1)))=_
      rw [spinBranchPolynomial_inverted D w nw]
      change (w^(m+1)/w^g*(h w-eps*h (-w)))*(spinBranchReciprocal D (w^2)/w^(2*m))/(2*(U w/w^(2*g+1)))=_
      calc
        _ = (w^(m+1)*w^(2*g+1)/(w^g*w^(2*m)))*((h w-eps*h (-w))*spinBranchReciprocal D (w^2)/(2*U w)) := by field_simp
        _ = _ := by rw [eb,mul_assoc (w^b),mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero g nw) (pow_ne_zero _ nw))]
  have eLim := (go.pow a).mul ((hs.add hn).div_const 2)
  have oLim := (go.pow b).mul (((hs.sub hn).mul pl).div (tendsto_const_nhds.mul ul) (by norm_num : (2:ℂ)*1≠0))
  rw [zero_pow apos.ne',zero_mul] at eLim
  rw [zero_pow bpos.ne',zero_mul] at oLim
  have even : Tendsto (fun w=>spinBranchTraceEven S s (t w).1/(t w).1^N) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    eLim.congr' (identity.mono fun _ h=>h.1.symm)
  have odd : Tendsto (fun w=>spinBranchTraceOdd S D s (t w).1) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    oLim.congr' (identity.mono fun _ h=>h.2.symm)
  constructor
  · exact (even.comp spinBranchInfinityParam_surrounds).congr' (Eventually.of_forall fun z=>by simp [t,spinBranchInfinityParam,complex_sqrt_square,div_eq_mul_inv])
  · exact (odd.comp spinBranchInfinityParam_surrounds).congr' (Eventually.of_forall fun z=>by simp [t,spinBranchInfinityParam,complex_sqrt_square])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchTraces_at_infinity

