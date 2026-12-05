import TwoAxisHelicoid.PaperAProperlyExhaustedSingleSublevelGivesAnExplicitHarmonicIdealEdgeBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff ComplexOrder

/-- A bounded harmonic test whose positive superlevels have a proper
superharmonic exhaustion contributes zero upper boundary value on the
whole middle ideal edge, uniformly also for tangential approaches. -/
theorem bounded_harmonic_tests_with_properly_exhausted_positive_superlevels_vanish_above_at_the_ideal_edge
    {A:ℝ}(ap:0<A)(u:ℂ→ℝ)(B:ℝ)
    (har:∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→HarmonicAt u z)
    (cap:∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→u z≤B)
    (exhaust:∀e>0,∃F:ℂ→ℝ,(∀b:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→e<u z→b≤F z) ∧
      ∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→e<u z→AnalyticAt ℝ F z ∧ (Δ F) z≤0):
    ∀ε>0,∃d>0,∀z:ℂ,0<z.re→z.re<d→|z.im|≤A/2→u z<ε:=by
  intro ε ep
  let a:=A/4
  have aa:0<a:=by dsimp [a];positivity
  have aA:a<A:=by dsimp [a];linarith
  let b:=max B 0+ε
  let H:=b-ε/2
  have hp:0<H:=by dsimp [H,b];linarith only [le_max_right B 0,ep]
  let g:=fun x:ℝ=>H/a^2*(x-a)^2
  have ct:Continuous g:=by unfold g;fun_prop
  have at0:g 0=H:=by dsimp [g];field_simp;ring
  obtain ⟨d,dp,small⟩:=Metric.mem_nhds_iff.mp (ct.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (show b-ε<g 0 by rw [at0];dsimp [H];linarith)))
  refine ⟨min a d,lt_min aa dp,?_⟩
  intro z xp xu yi
  have za:z.re<a:=xu.trans_le (min_le_left _ _)
  have zd:z.re<d:=xu.trans_le (min_le_right _ _)
  have test:b-ε<g z.re:=small (by rwa [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos xp])
  let y:=z.im
  have window{v:ℝ}(h:v∈Icc (y-a) (y+a)):v∈Icc (-A) A:=by
    obtain ⟨lo,hi⟩:=abs_le.mp yi
    dsimp [y,a] at h
    exact ⟨by linarith only [lo,h.1,ap],by linarith only [hi,h.2,ap]⟩
  have middle{v:ℝ}(h:v∈Ioo (y-a) (y+a)):v∈Ioo (-A) A:=by
    obtain ⟨lo,hi⟩:=abs_le.mp yi
    dsimp [y,a] at h
    exact ⟨by linarith only [lo,h.1,ap],by linarith only [hi,h.2,ap]⟩
  let h:=fun w:ℂ=>b-u w
  have hh(w:ℂ)(wr:w.re∈Ioc (0:ℝ) a)(wi:w.im∈Icc (y-a) (y+a)):HarmonicAt h w:=
    (harmonicAt_const (c:=b)).sub (har _ ⟨wr.1,wr.2.trans aA.le⟩ (window wi))
  have pos(w:ℂ)(wr:w.re∈Ioc (0:ℝ) a)(wi:w.im∈Icc (y-a) (y+a)):0≤h w:=by
    have ub:=cap w ⟨wr.1,wr.2.trans aA.le⟩ (window wi)
    dsimp [h,b];linarith only [ub,le_max_left B 0,ep]
  obtain ⟨F,grow,δ,δp,super⟩:=exhaust (ε/2) (half_pos ep)
  have level(w:ℂ)(less:h w<H):ε/2<u w:=by dsimp [h,H] at less;linarith
  have bnd:=one_exhausted_harmonic_sublevel_gives_a_quantitative_barrier_on_each_shifted_ideal_rectangle
    aa y h hh pos hp (by
      refine ⟨F,?_,δ,δp,?_⟩
      · intro k
        obtain ⟨x,xp,bd⟩:=grow k
        exact ⟨x,xp,fun w wr wa wi le=>bd w wr (wa.trans aA) (middle wi) (level w le)⟩
      · exact fun w wr wa wi le=>super w wr (wa.trans aA) (middle wi) (level w le))
    z ⟨xp,za⟩ (show z.im∈Ioo (y-a) (y+a) by dsimp [y];constructor <;> linarith)
  have bg:g z.re≤b-u z:=by simpa only [y,sub_self,zero_pow (by decide:2≠0),sub_zero,g,h] using bnd
  linarith only [test,bg]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_harmonic_tests_with_properly_exhausted_positive_superlevels_vanish_above_at_the_ideal_edge
