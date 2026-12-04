import TwoAxisHelicoid.PaperCauchyTailInSpatialComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric

/-- A property holding eventually on every sequence approaching the same
completion point holds on a fixed ordinary metric neighborhood of the tail. -/
theorem uniform_neighborhood_of_asymptotic_sequence_tests
    {M:Type*} [PseudoMetricSpace M] {u:ℕ→M} (cu:CauchySeq u) (P:M→Prop)
    (test:∀ w:ℕ→M,Tendsto (fun n=>dist (u n) (w n)) atTop (𝓝 0) → ∀ᶠ n in atTop,P (w n)) :
    ∃ d:ℝ,0<d ∧ ∀ᶠ n in atTop,∀ q,dist (u n) q<d → P q := by
  classical
  by_contra missing
  have pick(i:ℕ):∃ j:ℕ,i≤j ∧ ∃ q,dist (u j) q<1/((i:ℝ)+1) ∧ ¬P q:=by
    let r:=1/((i:ℝ)+1)
    have rp:0<r:=by dsimp [r];positivity
    have freq:∃ᶠ j in atTop,∃ q,dist (u j) q<r ∧ ¬P q:=by
      change ¬∀ᶠ j in atTop,¬∃ q,dist (u j) q<r ∧ ¬P q
      intro all
      apply missing ⟨r,rp,?_⟩
      filter_upwards [all] with j h
      intro q hq
      by_contra bad
      exact h ⟨q,hq,bad⟩
    exact frequently_atTop.mp freq i
  choose j large w close bad using pick
  have small:Tendsto (fun n=>dist (u (j n)) (w n)) atTop (𝓝 0):=squeeze_zero (fun _=>dist_nonneg) (fun n=>(close n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have t:Tendsto (fun n=>dist (u n) (u (j n))) atTop (𝓝 0):=by
    apply Metric.tendsto_atTop.mpr
    intro ε ep
    obtain ⟨N,run⟩:=Metric.cauchySeq_iff.mp cu ε ep
    refine ⟨N,fun n hn=>?_⟩
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using run n hn (j n) (hn.trans (large n))
  have tot:Tendsto (fun n=>dist (u n) (w n)) atTop (𝓝 0):=squeeze_zero (fun _=>dist_nonneg)
    (fun n=>dist_triangle (u n) (u (j n)) (w n)) (by simpa only [add_zero] using t.add small)
  obtain ⟨n,yes⟩:=(test w tot).exists
  exact bad n yes

theorem cauchy_of_asymptotic_distance {M:Type*} [PseudoMetricSpace M] {u w:ℕ→M}
    (cu:CauchySeq u) (near:Tendsto (fun n=>dist (u n) (w n)) atTop (𝓝 0)) : CauchySeq w := by
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨N,center⟩:=Metric.cauchySeq_iff.mp cu (ε/3) (by positivity)
  obtain ⟨k,ne⟩:=eventually_atTop.mp (near.eventually (Iio_mem_nhds (show 0<ε/3 by positivity)))
  refine ⟨max N k,?_⟩
  intro n hn m hm
  have a:=ne n ((le_max_right N k).trans hn)
  have b:=ne m ((le_max_right N k).trans hm)
  change dist (u n) (w n)<ε/3 at a
  change dist (u m) (w m)<ε/3 at b
  have c:=center n ((le_max_left N k).trans hn) m ((le_max_left N k).trans hm)
  linarith [dist_triangle (w n) (u n) (w m),dist_triangle (u n) (u m) (w m),dist_comm (w n) (u n)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_neighborhood_of_asymptotic_sequence_tests
#print axioms TwoAxisHelicoid.Paper.cauchy_of_asymptotic_distance
