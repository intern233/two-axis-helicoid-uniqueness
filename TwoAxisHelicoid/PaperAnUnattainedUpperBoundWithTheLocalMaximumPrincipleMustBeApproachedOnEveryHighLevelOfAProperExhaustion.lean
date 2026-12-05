import TwoAxisHelicoid.SurfaceHarmonicComparison
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- If a continuous observation is cofinally arbitrarily close to its limit
supremum and has the local maximum plateau property below that supremum,
then an omitted supremum outside a compact set forces near-supremum points
on every sufficiently high level of one and the same proper exhaustion. -/
theorem a_cofinal_unattained_supremum_with_the_maximum_principle_is_approached_on_every_large_exhaustion_level
    {M:Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
    (r:M→ℝ) (pr:IsProperMap r) (esc:Tendsto r (cocompact M) atTop) (f:M→ℝ) (cf:Continuous f)
    {s:ℝ} (upper:∀p,f p≤s) (sup:∀b<s,∃ᶠ p in cocompact M,b<f p)
    (plateau:∀p, f p<s → IsLocalMax f p → ∀ᶠ q in 𝓝 p,f q=f p)
    (omission:∀ᶠ p in cocompact M, f p≠s):
    ∀ c<s,∀ᶠ R:ℝ in atTop,∃p:M,r p=R ∧ c<f p := by
  intro c small
  obtain ⟨K,compact,out⟩:=mem_cocompact.mp omission
  obtain ⟨A,bound⟩:=(compact.image pr.continuous).bddAbove
  let a:=A+1
  have lt0 (p:M) (hp:a≤r p):f p<s:=lt_of_le_of_ne (upper p) (out (fun k=>by
    have b:=bound (mem_image_of_mem r k)
    dsimp [a] at hp;linarith))
  let E:=r ⁻¹' ({a}:Set ℝ)
  have edge:IsCompact E:=pr.isCompact_preimage (isCompact_singleton (x:=a))
  have cap:∃b<s,c≤b ∧ ∀p∈E,f p≤b:=by
    by_cases non:E.Nonempty
    · obtain ⟨p,hp,maximal⟩:=edge.exists_isMaxOn non cf.continuousOn
      have eq:r p=a:=hp
      refine ⟨max c (f p),max_lt small (lt0 p eq.ge),le_max_left _ _,?_⟩
      exact fun q h=>(maximal h).trans (le_max_right _ _)
    · exact ⟨c,small,le_rfl,fun p h=>False.elim (non ⟨p,h⟩)⟩
  obtain ⟨b,bs,cb,left⟩:=cap
  obtain ⟨p,high,far⟩:=((sup b bs).and_eventually (esc.eventually_gt_atTop a)).exists
  filter_upwards [eventually_gt_atTop (r p)] with R Rbig
  by_contra! miss
  let T:=r ⁻¹' Icc a R
  have ct:IsCompact T:=pr.isCompact_preimage isCompact_Icc
  have result:=compact_boundary_maximum_principle (K:=T) (u:=fun q=>f q-b) ct
    (cf.sub continuous_const).continuousOn (by
      intro q hq notInterior
      change r q∈Icc a R at hq
      by_cases l:r q=a
      · exact sub_nonpos.mpr (left q (show q∈E from l))
      by_cases h:r q=R
      · exact sub_nonpos.mpr ((miss q h).trans cb)
      apply False.elim (notInterior ?_)
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (pr.continuous.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm l)) (lt_of_le_of_ne hq.2 h)))
      exact preimage_mono Ioo_subset_Icc_self) (by
      intro q hq _ mx
      have h:q∈T:=interior_subset hq
      have original:IsLocalMax f q:=mx.mono (fun y hy=>by change f y-b≤f q-b at hy;linarith)
      exact (plateau q (lt0 q h.1) original).mono fun y e=>congrArg (fun x:ℝ=>x-b) e)
  exact high.not_ge (sub_nonpos.mp (result p ⟨far.le,Rbig.le⟩))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_cofinal_unattained_supremum_with_the_maximum_principle_is_approached_on_every_large_exhaustion_level
