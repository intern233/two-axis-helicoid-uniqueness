import TwoAxisHelicoid.PaperSpinBranchTrace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter
open scoped Topology

/-- Along the actual ramification parameter both descents have finite limits.
The odd difference quotient controls the only apparent first-order pole. -/
theorem spinBranchTraces_ramification_limit {S D : Finset ℂ} {s : ℂ→ℂ→ℂ}
    (sec : SpinBranchFiniteSection S D s) (e : ℂ) (branch : e∈S) :
    ∃ a b : ℂ,Tendsto (fun w=>spinBranchTraceEven S s (e+w^2)) (𝓝[≠] (0:ℂ)) (𝓝 a) ∧
      Tendsto (fun w=>spinBranchTraceOdd S D s (e+w^2)) (𝓝[≠] (0:ℂ)) (𝓝 b) := by
  obtain ⟨h,hol,germ⟩ := sec.2 e branch
  obtain ⟨c,diff⟩ := spinBranch_odd_difference_quotient hol
  let X := fun w : ℂ=>e+w^2
  let U := fun w : ℂ=>spinBranchRamificationUnit S e (X w)
  have xlim : Tendsto X (𝓝[≠] (0:ℂ)) (𝓝 e) := by
    have cont : ContinuousAt X 0 := by dsimp [X]; fun_prop
    have h : X 0=e := by simp [X]
    exact h ▸ cont.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨unit,uz,_⟩ := spinBranchRamificationUnit_properties S e
  have ulim : Tendsto U (𝓝[≠] (0:ℂ)) (𝓝 (spinBranchRamificationUnit S e e)) := unit.continuousAt.tendsto.comp xlim
  have negw : Tendsto (fun w : ℂ=> -w) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : Tendsto (fun w : ℂ=> -w) (𝓝[≠] (0:ℂ)) (𝓝 (-(0:ℂ))) := continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [neg_zero] using h
    · filter_upwards [self_mem_nhdsWithin] with w h
      exact neg_ne_zero.mpr h
  have hs : Tendsto h (𝓝[≠] (0:ℂ)) (𝓝 (h 0)) := hol.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hn := hs.comp negw
  have poly (D' : Finset ℂ) := (spinBranchPolynomial_analytic D' e).continuousAt.tendsto.comp xlim
  have both : ∀ᶠ w in 𝓝[≠] (0:ℂ),
      (spinBranchTraceEven S s (X w)=((if e∈D then h w/w else h w)+(if e∈D then h (-w)/(-w) else h (-w)))/2) ∧
      (spinBranchTraceOdd S D s (X w)=((if e∈D then h w/w else h w)-(if e∈D then h (-w)/(-w) else h (-w)))*spinBranchPolynomial D (X w)/(2*(w*U w))) := by
    filter_upwards [germ,negw.eventually germ] with w hw hnw
    have sheet := spinBranchTraces_on_sheet D s (X w) (w*U w) (spinBranchRamificationParam_on_curve S branch w)
    change s (X w) (w*U w)=_ at hw
    change s (e+(-w)^2) (-w*spinBranchRamificationUnit S e (e+(-w)^2))=_ at hnw
    simp only [neg_sq,neg_mul] at hnw
    change s (X w) (-(w*U w))=_ at hnw
    rw [hw,hnw] at sheet
    exact sheet
  by_cases pole : e∈D
  · refine ⟨c/2,((h 0+h 0)*spinBranchPolynomial (D.erase e) e)/(2*spinBranchRamificationUnit S e e),?_,?_⟩
    · apply (diff.div_const 2).congr'
      filter_upwards [both,self_mem_nhdsWithin] with w hw nw
      rw [hw.1,ite_eq_left pole,ite_eq_left pole]
      simp [sub_eq_add_neg,add_div,neg_div,div_neg]
    · apply (((hs.add hn).mul (poly (D.erase e))).div (tendsto_const_nhds.mul ulim) (mul_ne_zero (by norm_num) uz)).congr'
      filter_upwards [both,self_mem_nhdsWithin,ulim.eventually_ne uz] with w hw nw un
      rw [hw.2,ite_eq_left pole,ite_eq_left pole,spinBranchPolynomial_factor D pole]
      change ((h w+h (-w))*spinBranchPolynomial (D.erase e) (X w))/(2*U w)=((h w/w-h (-w)/(-w))*((e+w^2-e)*spinBranchPolynomial (D.erase e) (X w)))/(2*(w*U w))
      rw [add_sub_cancel_left]
      field_simp [show w≠0 from nw,un]
      ring
  · refine ⟨(h 0+h 0)/2,c*spinBranchPolynomial D e/(2*spinBranchRamificationUnit S e e),?_,?_⟩
    · apply ((hs.add hn).div_const 2).congr'
      filter_upwards [both] with w hw
      change (h w+h (-w))/2=spinBranchTraceEven S s (X w)
      simpa only [ite_eq_right pole] using hw.1.symm
    · apply ((diff.mul (poly D)).div (tendsto_const_nhds.mul ulim) (mul_ne_zero (by norm_num) uz)).congr'
      filter_upwards [both,self_mem_nhdsWithin,ulim.eventually_ne uz] with w hw nw un
      rw [hw.2,ite_eq_right pole,ite_eq_right pole]
      change (((h w-h (-w))/w)*spinBranchPolynomial D (X w))/(2*U w)=(h w-h (-w))*spinBranchPolynomial D (X w)/(2*(w*U w))
      field_simp [show w≠0 from nw,un]

/-- The two traces have removable finite limits on the true base plane at
every branch value. All approaches in the base are captured by the local
parameter, despite the lack of a globally continuous square-root sheet. -/
theorem spinBranchTraces_base_limit {S D : Finset ℂ} {s : ℂ→ℂ→ℂ}
    (sec : SpinBranchFiniteSection S D s) (e : ℂ) (branch : e∈S) :
    ∃ a b : ℂ,Tendsto (spinBranchTraceEven S s) (𝓝[≠] e) (𝓝 a) ∧
      Tendsto (spinBranchTraceOdd S D s) (𝓝[≠] e) (𝓝 b) := by
  obtain ⟨a,b,al,bl⟩ := spinBranchTraces_ramification_limit sec e branch
  let root := fun z : ℂ=>Complex.sqrt (z-e)
  have go : Tendsto root (𝓝[≠] e) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have sq : ContinuousAt Complex.sqrt (e-e) := by rw [sub_self]; exact Complex.continuousAt_sqrt (Or.inl (by simp))
    have sc : ContinuousAt root e := sq.comp (f:=fun z : ℂ=>z-e) (continuousAt_id.sub continuousAt_const)
    have eq : root e=0 := by simp [root]
    refine ⟨eq ▸ sc.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z nz
    change root z≠0
    intro bad
    have eq := complex_sqrt_square (z-e)
    change root z^2=z-e at eq
    exact nz (sub_eq_zero.mp (by simpa [bad] using eq.symm))
  refine ⟨a,b,?_,?_⟩
  · exact (al.comp go).congr' (Eventually.of_forall fun z=>by simp [root,complex_sqrt_square])
  · exact (bl.comp go).congr' (Eventually.of_forall fun z=>by simp [root,complex_sqrt_square])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchTraces_ramification_limit
#print axioms TwoAxisHelicoid.Paper.spinBranchTraces_base_limit

