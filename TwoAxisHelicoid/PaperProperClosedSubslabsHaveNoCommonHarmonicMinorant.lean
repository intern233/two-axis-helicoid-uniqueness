import TwoAxisHelicoid.PaperCKMRArbitraryConformalChart
import TwoAxisHelicoid.PaperCKMRWeakComparison
import TwoAxisHelicoid.DiskMobiusDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology InnerProductSpace Laplacian Bornology
open scoped Topology ContDiff
/-- In a finite slab whose closed interior substrips can leave the
parameter disk only at horizontal infinity, opposite distances from the
two boundary planes have no nonzero common nonnegative harmonic minorant.
No boundary extension of any of the functions is assumed. -/
theorem bounded_harmonic_minorants_of_both_sides_of_a_proper_conformal_slab_vanish
    {x y h u:ℂ→ℝ}{lo hi:ℝ}
    (px:∀z∈complexUnitDisk,HarmonicAt x z)(py:∀z∈complexUnitDisk,HarmonicAt y z)
    (ph:∀z∈complexUnitDisk,HarmonicAt h z)(pu:∀z∈complexUnitDisk,HarmonicAt u z)
    (eqLen:∀z∈complexUnitDisk,(planePartial 1 x z)^2+(planePartial 1 y z)^2+(planePartial 1 h z)^2=
      (planePartial I x z)^2+(planePartial I y z)^2+(planePartial I h z)^2)
    (orth:∀z∈complexUnitDisk,planePartial 1 x z*planePartial I x z+planePartial 1 y z*planePartial I y z+
      planePartial 1 h z*planePartial I h z=0)
    (slab:∀z∈complexUnitDisk,h z∈Ioo lo hi)
    (escape:∀b c:ℝ,lo<b→c<hi→∀B:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→h z∈Icc b c→B<x z*x z+y z*y z)
    (minor:∀z∈complexUnitDisk,0≤u z ∧ u z≤h z-lo ∧ u z≤hi-h z):
    ∀z∈complexUnitDisk,u z=0:=by
  let P:=fun z=>x z*x z+y z*y z
  let F:=fun z=>Real.log (P z)-2*(h z*h z)
  have hc(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt h z:=(ph z hz).1.continuousAt
  have uc(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt u z:=(pu z hz).1.continuousAt
  let C:=2*(max |lo| |hi|)^2
  have hh(z:ℂ)(hz:z∈complexUnitDisk):2*(h z*h z)≤C:=by
    have hb:|h z|≤max |lo| |hi|:=abs_le.mpr ⟨by linarith [(slab z hz).1,neg_abs_le lo,le_max_left |lo| |hi|],by linarith [(slab z hz).2,le_abs_self hi,le_max_right |lo| |hi|]⟩
    dsimp [C]
    rw [←pow_two]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hb.trans (le_abs_self _))) (by norm_num)
  intro z hz
  apply le_antisymm _ (minor z hz).1
  by_contra! positive
  let δ:=min (u z) (min (h z-lo) (hi-h z))/2
  have dp:0<δ:=half_pos (lt_min positive (lt_min (sub_pos.mpr (slab z hz).1) (sub_pos.mpr (slab z hz).2)))
  have du:δ<u z:=by dsimp [δ];linarith [min_le_left (u z) (min (h z-lo) (hi-h z))]
  have dl:δ<h z-lo:=by dsimp [δ];linarith [min_le_right (u z) (min (h z-lo) (hi-h z)),min_le_left (h z-lo) (hi-h z),(slab z hz).1]
  have dr:δ<hi-h z:=by dsimp [δ];linarith [min_le_right (u z) (min (h z-lo) (hi-h z)),min_le_right (h z-lo) (hi-h z),(slab z hz).2]
  let b:=lo+δ
  let c:=hi-δ
  let U:={w∈complexUnitDisk|h w∈Ioo b c}
  have bz:lo<b:=by dsimp [b];linarith
  have cz:c<hi:=by dsimp [c];linarith
  have oz:IsOpen U:=isOpen_iff_mem_nhds.mpr fun w hw=>inter_mem (isOpen_ball.mem_nhds hw.1)
    ((hc w hw.1).preimage_mem_nhds (isOpen_Ioo.mem_nhds hw.2))
  have sub:U⊆complexUnitDisk:=fun _ hw=>hw.1
  have zu:z∈U:=⟨hz,by constructor <;> dsimp [b,c] <;> linarith⟩
  obtain ⟨r,r1,large⟩:=escape b c bz cz (Real.exp (max 1 C))
  let K:=closedBall (0:ℂ) r
  have kd:K⊆complexUnitDisk:=fun w hw=>lt_of_le_of_lt hw r1
  let f:=fun w=>δ-u w
  have side(w:ℂ)(hw:w∈complexUnitDisk)(no:w∉U):0≤f w:=by
    have e:¬(b<h w ∧ h w<c):=fun e=>no ⟨hw,e⟩
    rcases le_or_gt (h w) b with low|high
    · dsimp [f,b] at *;linarith [(minor w hw).2.1]
    · have cu:c≤h w:=le_of_not_gt (fun H=>e ⟨high,H⟩)
      dsimp [f,c] at *;linarith [(minor w hw).2.2]
  have lower:∀w∈U,δ-(hi-lo)≤f w:=fun w hw=>by dsimp [f];linarith [(minor w hw.1).2.1,(slab w hw.1).2]
  have bar(w:ℂ)(wu:w∈U)(wk:w∉K):0≤F w ∧ AnalyticAt ℝ F w ∧ (Δ F) w≤0:=by
    have wr:r<‖w‖:=lt_of_not_ge (fun g=>wk (by simpa only [K,mem_closedBall,dist_zero_right] using g))
    have big:=large w wu.1 wr ⟨wu.2.1.le,wu.2.2.le⟩
    have d0:0<P w:=lt_trans (Real.exp_pos _) big
    have gt:max 1 C<Real.log (P w):=(Real.lt_log_iff_exp_lt d0).mpr big
    obtain ⟨an,sup⟩:=conformal_ckmr_laplacian_le_neg_height_energy (px w wu.1) (py w wu.1) (ph w wu.1)
      (eqLen w wu.1) (orth w wu.1) (by exact (Real.one_le_exp (by linarith [le_max_left (1:ℝ) C])).trans big.le)
    refine ⟨by dsimp [F];linarith [le_max_right (1:ℝ) C,hh w wu.1],an,sup.trans ?_⟩
    nlinarith only [sq_nonneg (planePartial 1 h w),sq_nonneg (planePartial I h w)]
  have all:=bounded_chart_weak_exhaustion_comparison (f:=f) (F:=F) (K:=K) oz (isBounded_ball.subset sub) (isCompact_closedBall _ _)
    (fun w wk=>(continuousAt_const.sub (uc w (kd wk))).continuousWithinAt)
    (fun w wk no=>side w (kd wk) no)
    (fun w wu=>by
      have hf:HarmonicAt f w:=(harmonicAt_const δ).sub (pu w wu.1)
      exact ⟨_root_.HarmonicAt.analyticAt hf,(hf.2.self_of_nhds).le⟩)
    ⟨_,lower⟩ bar (fun w edge=>by
      by_cases wd:w∈complexUnitDisk
      · left
        have wu:w∉U:=fun e=>edge.2 (by simpa only [oz.interior_eq] using e)
        intro ε ep
        have fc:ContinuousAt f w:=continuousAt_const.sub (uc w wd)
        have near:=fc.preimage_mem_nhds (Ioi_mem_nhds (show -ε<f w by linarith [side w wd wu]))
        filter_upwards [mem_nhdsWithin_of_mem_nhds near] with b hb
        exact (show -ε<f b from hb).le
      · right
        have wnorm:1≤‖w‖:=le_of_not_gt (fun e=>wd (by simpa using e))
        apply Filter.tendsto_atTop.mpr
        intro B
        obtain ⟨s,s1,far⟩:=escape b c bz cz (Real.exp (B+C))
        have around:{v:ℂ|s<‖v‖}∈𝓝 w:=continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (s1.trans_le wnorm))
        filter_upwards [mem_nhdsWithin_of_mem_nhds around,self_mem_nhdsWithin] with v near hv
        have big:=far v hv.1 near ⟨hv.2.1.le,hv.2.2.le⟩
        have log:B+C<Real.log (P v):=(Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) big)).mpr big
        dsimp [F]
        linarith [hh v hv.1])
  have bad:=all z zu
  exact (not_le_of_gt du) (by simpa [f] using bad)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_harmonic_minorants_of_both_sides_of_a_proper_conformal_slab_vanish
