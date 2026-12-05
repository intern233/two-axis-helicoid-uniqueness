import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Function
open scoped Topology
/-- Near an unrelated ideal point a full collar sector misses the
entire proper material line, including its compact middle. -/
theorem ideal_sector_away_from_two_ends_avoids_line
    {M:Type*}[TopologicalSpace M](d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rr:r<R)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (γ:ℝ→M)(cg:Continuous γ)(p n u:RoundEndIdealCircle r)
    (pos:Tendsto (d ∘ γ) atTop (𝓝 (p:ℂ)))(neg:Tendsto (fun t=>d (γ (-t))) atTop (𝓝 (n:ℂ)))
    (up:u≠p)(un:u≠n):
    ∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (u:ℂ),d.symm z∉range γ:=by
  obtain ⟨U,P,ou,op,uu,pp,disP⟩:=t2_separation (show (u:ℂ)≠(p:ℂ) from fun eq=>up (Subtype.ext eq))
  obtain ⟨V,Q,ov,oq,vv,qq,disQ⟩:=t2_separation (show (u:ℂ)≠(n:ℂ) from fun eq=>un (Subtype.ext eq))
  obtain ⟨a,allP⟩:=eventually_atTop.mp (pos.eventually (op.mem_nhds pp))
  obtain ⟨b,allQ⟩:=eventually_atTop.mp (neg.eventually (oq.mem_nhds qq))
  let K:=γ '' Icc (-b) a
  obtain ⟨t,rt,off⟩:=escape K (isCompact_Icc.image cg)
  have small(c:ℝ)(rc:r<c):∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (u:ℂ),‖z‖<c:=by
    apply mem_nhdsWithin_of_mem_nhds
    exact continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (u.property.trans_lt rc))
  filter_upwards [self_mem_nhdsWithin,small R rr,small t rt,
    mem_nhdsWithin_of_mem_nhds (ou.mem_nhds uu),mem_nhdsWithin_of_mem_nhds (ov.mem_nhds vv)] with z rz zR zt zu zv
  rintro ⟨v,ev⟩
  have dz:d (γ v)=z:=by rw [ev];apply d.right_inv;rw [target];exact ⟨rz,zR⟩
  by_cases hi:a≤v
  · exact Set.disjoint_left.mp disP zu (dz ▸ allP v hi)
  by_cases lo:b≤ -v
  · have posQ:=allQ (-v) lo
    simp only [neg_neg] at posQ
    exact Set.disjoint_left.mp disQ zv (dz ▸ posQ)
  exact off z rz zt ⟨v,⟨by linarith,by linarith⟩,ev⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ideal_sector_away_from_two_ends_avoids_line
