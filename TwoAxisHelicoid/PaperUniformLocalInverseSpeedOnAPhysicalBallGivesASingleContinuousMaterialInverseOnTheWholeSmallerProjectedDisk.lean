import TwoAxisHelicoid.PaperAUniformlyExpandingEndPrimitiveHasLocalInverseChartsWithControlledOriginalPhysicalSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Ambient properness and a uniform local inverse speed on a physical
ball extend the inverse through a full Euclidean disk of prescribed radius. -/
theorem local_projection_inverse_speed_on_a_physical_ball_gives_one_continuous_section_on_the_entire_guarded_disk
    {M V:Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (X:M→V) (pr:IsProperMap X) (G:M→ℂ) (cg:Continuous G) {U:Set M}
    (localMap:IsLocalHomeomorph (fun q:U=>G q)) (p:M) {C R:ℝ} (cp:0≤C) (rp:0<R)
    (inside:X ⁻¹' closedBall (X p) (C*R)⊆U)
    (disks:∀q∈U,∃r>0,∃D:PhysicalProjectionInverseDisk G X U C q r,∀ᶠ s in 𝓝 q,D.sectionMap (G s)=s):
    ∃F:ℂ→M,ContinuousOn F (ball (G p) R) ∧ F (G p)=p ∧
      ∀z∈ball (G p) R,F z∈U ∧ G (F z)=z:=by
  classical
  let K:=X ⁻¹' closedBall (X p) (C*R)
  have pk:p∈U:=inside (mem_closedBall_self (mul_nonneg cp rp.le))
  have compact:IsCompact K:=pr.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨r,positive,uniform⟩:=compact_uniform_physical_projection_inverse_disks cg compact (fun q h=>disks q (inside h))
  let D:=ball (G p) R
  have paths(z:D):∃γ:unitInterval→U,Continuous γ ∧ (γ 0:M)=p ∧
      (∀t:unitInterval,G (γ t)=G p+(t:ℝ) • ((z:ℂ)-G p)) ∧ ((z:ℂ)=G p → ∀t,(γ t:M)=p):=by
    by_cases eq:(z:ℂ)=G p
    · exact ⟨fun _=>⟨p,pk⟩,continuous_const,rfl,fun t=>by simp [eq],fun _ _=>rfl⟩
    let v:ℂ:=z.val-G p
    have vR:‖v‖≤R:=by simpa only [v,←dist_eq_norm] using (mem_ball.mp z.property).le
    have guard(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(q:M)(_e:G q=G p+t • v)(sp:dist (X q) (X p)≤C*(t*‖v‖)):q∈K:=by
      apply mem_closedBall.mpr
      exact sp.trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans vR) cp)
    obtain ⟨f,cf,base,ray⟩:=physical_ray_lift_from_uniform_guarded_inverse_disks G X U K p pk v positive guard uniform
    exact ⟨f,cf,base,ray,fun h=>False.elim (eq h)⟩
  choose lift continuous start covers centered using paths
  let f:C(unitInterval×D,ℂ):=⟨fun w=>G p+(w.1:ℝ) • ((w.2:ℂ)-G p),by fun_prop⟩
  let g:=fun w:unitInterval×D=>lift w.2 w.1
  have base:Continuous (fun z:D=>g (0,z)):=by
    have eq:(fun z:D=>g (0,z))=fun _=> (⟨p,pk⟩:U):=funext fun z=>Subtype.ext (start z)
    rw [eq];exact continuous_const
  have all:Continuous g:=localMap.continuous_lift (T2Space.isSeparatedMap _) f (funext fun w=>covers w.2 w.1) base continuous
  let σ:=fun z:D=>(g (1,z):M)
  have con:Continuous σ:=continuous_subtype_val.comp (all.comp (continuous_const.prodMk continuous_id))
  let F:=fun z:ℂ=>if h:z∈D then σ ⟨z,h⟩ else p
  have agree (z:D):F z=σ z:=dite_eq_left z.property
  have cF:ContinuousOn F D:=continuousOn_iff_continuous_domRestrict.mpr (con.congr fun z=>(agree z).symm)
  have center:(G p)∈D:=mem_ball_self rp
  refine ⟨F,cF,(agree ⟨G p,center⟩).trans (centered _ rfl 1),?_⟩
  intro z hz
  rw [←show (⟨z,hz⟩:D).val=z from rfl,agree]
  refine ⟨(g (1,⟨z,hz⟩)).property,?_⟩
  have h:=covers (⟨z,hz⟩:D) 1
  change G (σ ⟨z,hz⟩)=G p+(1:ℝ) • (z-G p) at h
  rw [one_smul] at h
  exact h.trans (by abel)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_projection_inverse_speed_on_a_physical_ball_gives_one_continuous_section_on_the_entire_guarded_disk
