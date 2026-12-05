import TwoAxisHelicoid.PaperFiniteHeightConjugateWindowCannotCollapseToMinusInfinity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff

/-- Neither the marked pole nor spatial infinity can account for all
samples in any finite face-coordinate window. An omitted compact
annulus separates the near-pole and far-out subharmonic potentials; they
therefore patch without any differential estimate on the transition band. -/
theorem local_logarithmic_barriers_force_a_compact_regular_annulus_in_a_halfplane_face_window
    {J:ℂ→ℂ}(ja:AnalyticOnNhd ℂ J complexUnitDisk){L:ℝ}(lp:0<L)
    (above:∀z∈complexUnitDisk,0<(J z).re)(contact:(0:ℂ)∈closure (J '' complexUnitDisk))
    (r Q:ℂ→ℝ)(rc:∀z∈complexUnitDisk,ContinuousAt r z)(rp:∀z∈complexUnitDisk,0<r z)
    (logr:∀z∈complexUnitDisk,AnalyticAt ℝ (fun w=>Real.log (r w)) z ∧ 0≤(Δ (fun w=>Real.log (r w))) z)
    (qc:∀z∈complexUnitDisk,ContinuousAt Q z)
    (outer:∃R₀:ℝ,∀z∈complexUnitDisk,(J z).re<L→R₀<r z→AnalyticAt ℝ (-Q) z ∧ 0≤(Δ (-Q)) z)
    (grows:∀K:ℝ,∃R:ℝ,∀z∈complexUnitDisk,(J z).re<L→R<r z→K<Q z)
    (proper:∀a b:ℝ,0<a→b<L→∀R:ℝ,∃σ<1,∀z∈complexUnitDisk,σ<‖z‖→(J z).re∈Icc a b→R<r z)
    {d:ℝ}(dp:0<d):
    ∃ρ>0,∃R>ρ,∀η>0,∃z∈complexUnitDisk,(J z).re<η ∧ |(J z).im|<d ∧ r z∈Icc ρ R:=by
  by_contra! omitted
  obtain ⟨R₀,farLap⟩:=outer
  let K:=max 2 R₀
  have k2:2≤K:=le_max_left _ _
  have kR:R₀≤K:=le_max_right _ _
  let weight:=fun z=>max 0 (min 1 (r z-K))
  let F:=fun z=>Real.log (r z)-weight z*(Real.log (r z)+Q z)
  have fc(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt F z:=by
    have lg:ContinuousAt (fun w=>Real.log (r w)) z:=(Real.continuousAt_log (rp z hz).ne').comp (rc z hz)
    have wc:ContinuousAt weight z:=continuousAt_const.max (continuousAt_const.min ((rc z hz).sub continuousAt_const))
    exact lg.sub (wc.mul (lg.add (qc z hz)))
  have nearEq(z:ℂ)(rz:r z<K):F z=Real.log (r z):=by
    dsimp only [F,weight];rw [max_eq_left (min_le_right _ _ |>.trans (sub_nonpos.mpr rz.le)),zero_mul,sub_zero]
  have farEq(z:ℂ)(rz:K+1<r z):F z= -Q z:=by
    dsimp only [F,weight];rw [min_eq_left (by linarith),max_eq_right zero_le_one,one_mul];ring
  obtain ⟨τ,τp,no⟩:=omitted 1 zero_lt_one (K+1) (by linarith)
  have lap:∃τ>0,∀z∈complexUnitDisk,(J z).re<τ→|(J z).im|<d→AnalyticAt ℝ F z ∧ 0≤(Δ F) z:=by
    refine ⟨min τ L,lt_min τp lp,?_⟩
    intro z hz low side
    have miss:r z∉Icc 1 (K+1):=no z hz (low.trans_le (min_le_left _ _)) side
    rcases lt_or_ge (r z) 1 with close|outside
    · have eq:F=ᶠ[𝓝 z] fun w=>Real.log (r w):=((rc z hz).eventually_lt continuousAt_const (show r z<K by linarith)).mono nearEq
      refine ⟨(logr z hz).1.congr eq.symm,?_⟩
      rw [(laplacian_congr_nhds eq).self_of_nhds];exact (logr z hz).2
    · have rr:K+1<r z:=lt_of_not_ge (fun b=>miss ⟨outside,b⟩)
      have eq:F=ᶠ[𝓝 z] -Q:=(continuousAt_const.eventually_lt (rc z hz) rr).mono farEq
      refine ⟨(farLap z hz (low.trans_le (min_le_right _ _)) (by linarith)).1.congr eq.symm,?_⟩
      rw [(laplacian_congr_nhds eq).self_of_nhds];exact (farLap z hz (low.trans_le (min_le_right _ _)) (by linarith)).2
  have fp(a b C:ℝ)(ap:0<a)(bl:b<L):∃σ<1,∀z∈complexUnitDisk,σ<‖z‖→(J z).re∈Icc a b→F z<C ∨ 0<F z:=by
    obtain ⟨R,bound⟩:=grows (-C)
    obtain ⟨σ,σ1,big⟩:=proper a b ap bl (max R (K+1))
    refine ⟨σ,σ1,?_⟩
    intro z hz far hgt
    have rr:=big z hz far hgt
    rw [farEq z ((le_max_right _ _).trans_lt rr)]
    have :=bound z hz (hgt.2.trans_lt bl) ((le_max_left _ _).trans_lt rr)
    exact Or.inl (by linarith)
  obtain ⟨B,existsNear⟩:=proper_substrip_subharmonic_potential_cannot_collapse_on_a_whole_face_window ja lp above contact fc dp lap fp
  let ρ:=min 1 (Real.exp B)
  have ρp:0<ρ:=lt_min zero_lt_one (Real.exp_pos _)
  obtain ⟨L₀,large⟩:=grows (-B)
  let R:=max L₀ (K+1)
  have Rρ:ρ<R:=by have h:=min_le_left (1:ℝ) (Real.exp B);have k:=le_max_right L₀ (K+1);dsimp only [ρ,R];linarith
  obtain ⟨η,ep,empty⟩:=omitted ρ ρp R Rρ
  obtain ⟨z,hz,low,side,bnd⟩:=existsNear (min η L) (lt_min ep lp)
  have miss:r z∉Icc ρ R:=empty z hz (low.trans_le (min_le_left _ _)) side
  rcases lt_or_ge (r z) ρ with near|away
  · have small:r z<K:=by have le:=near.trans_le (min_le_left _ _);linarith
    rw [nearEq z small] at bnd
    exact (not_le_of_gt ((Real.log_lt_iff_lt_exp (rp z hz)).mpr (near.trans_le (min_le_right _ _)))) bnd
  · have far:R<r z:=lt_of_not_ge (fun hi=>miss ⟨away,hi⟩)
    rw [farEq z ((le_max_right _ _).trans_lt far)] at bnd
    linarith [large z hz (low.trans_le (min_le_right _ _)) ((le_max_left _ _).trans_lt far)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_logarithmic_barriers_force_a_compact_regular_annulus_in_a_halfplane_face_window
