import TwoAxisHelicoid.PaperPhysicalLogFiberEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology Metric
open scoped Topology ContDiff

theorem punctureLogSpace_closed {ι:Type*} (p:ι→ℂ):
    IsClosed {q:ℂ×(ι→ℂ) | ∀ i,Complex.exp (q.2 i)=q.1-p i} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq <;> fun_prop

theorem logWindow_nonzero_im_bound (n:ℕ) [NeZero n] (w:ℂ)
    (active:deckWindowWeight n (w.im/(2*Real.pi))≠0) : |w.im|≤2*Real.pi*n := by
  have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have pp:0<2*Real.pi:=by positivity
  have h:¬(w.im/(2*Real.pi)/n≤ -1 ∨ 1≤w.im/(2*Real.pi)/n):=by
    intro off
    exact active (by simp [deckWindowWeight,deckSquareBump_outside off])
  push Not at h
  have l: -1*(n:ℝ)<w.im/(2*Real.pi):=(lt_div_iff₀ np).mp h.1
  have u: w.im/(2*Real.pi)<1*(n:ℝ):=(div_lt_iff₀ np).mp h.2
  exact abs_le.mpr ⟨by linarith only [(lt_div_iff₀ pp).mp l],by linarith only [(div_lt_iff₀ pp).mp u]⟩

def totalLogCoverTest {ι:Type*} [Fintype ι] (p:ι→ℂ) (n:ℕ) (φ:ℂ→ℝ)
    (q:punctureLogSpace p):ℝ:=φ q.1.1*∏ i,deckWindowWeight n ((q.1.2 i).im/(2*Real.pi))

/-- The test occupies a compact subset of the total space. This bounds both
real and imaginary parts of all actual logarithms above the base support. -/
theorem totalLogCoverTest_compact {ι:Type*} [Fintype ι] (p:ι→ℂ) (n:ℕ) [NeZero n]
    (φ:ℂ→ℝ) (compact:HasCompactSupport φ) (away:∀ x∈tsupport φ,∀ i,x≠p i) :
    HasCompactSupport (totalLogCoverTest p n φ) := by
  classical
  have bound (i:ι):∃ R:ℝ,∀ z∈tsupport φ,|Real.log ‖z-p i‖|≤R := by
    have hc:ContinuousOn (fun z:ℂ=>Real.log ‖z-p i‖) (tsupport φ) := by
      intro z hz
      have d:ContinuousAt (fun u:ℂ=>‖u-p i‖) z:=by fun_prop
      exact (d.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (away z hz i)))).continuousWithinAt
    obtain ⟨R,H⟩:=(compact.image_of_continuousOn hc).isBounded.subset_closedBall (0:ℝ)
    exact ⟨R,fun z hz=>by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (H ⟨z,hz,rfl⟩)⟩
  choose R hR using bound
  let K:=tsupport φ ×ˢ Set.univ.pi (fun i=>closedBall (0:ℂ) (R i+2*Real.pi*n))
  have cK:IsCompact K:=compact.prod (isCompact_univ_pi (fun i=>isCompact_closedBall _ _))
  have cut: IsCompact ((Subtype.val:punctureLogSpace p→ℂ×(ι→ℂ)) ⁻¹' K):=
    (punctureLogSpace_closed p).isClosedEmbedding_subtypeVal.isCompact_preimage cK
  apply HasCompactSupport.intro cut
  intro q off
  by_contra nz
  apply off
  have nzprod:=mul_ne_zero_iff.mp (show φ q.1.1*(∏ i,deckWindowWeight n ((q.1.2 i).im/(2*Real.pi)))≠0 from nz)
  have base:=subset_tsupport _ nzprod.1
  refine ⟨base,?_⟩
  intro i _
  have active:=Finset.prod_ne_zero_iff.mp nzprod.2 i (Finset.mem_univ i)
  have normeq:Real.exp (q.1.2 i).re=‖q.1.1-p i‖:=by rw [←Complex.norm_exp,q.2 i]
  have re:(q.1.2 i).re=Real.log ‖q.1.1-p i‖:=by rw [←normeq,Real.log_exp]
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖q.1.2 i‖ ≤ |(q.1.2 i).re|+|(q.1.2 i).im|:=Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := add_le_add (re ▸ hR i q.1.1 base) (logWindow_nonzero_im_bound n _ active)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.totalLogCoverTest_compact
