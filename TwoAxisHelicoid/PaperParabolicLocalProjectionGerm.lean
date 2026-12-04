import TwoAxisHelicoid.PaperParabolicActualLeafJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped ContDiff

theorem parabolic_local_projection_germ {L:Set E3} (P:E3→L[ℝ]ℂ) {y:E3} (yl:y∈L)
    {V:Set L} (loc:IsLocalHomeomorphOn (fun p:L=>P (p:E3)) V) (yc:(⟨y,yl⟩:L)∈V)
    {f g:ℂ→E3} (cf:Tendsto f (𝓝 0) (𝓝 y)) (cg:Tendsto g (𝓝 0) (𝓝 y))
    (fl:∀ᶠ t in 𝓝 0,f t∈L) (gl:∀ᶠ t in 𝓝 0,g t∈L)
    (eq:(P ∘ f)=ᶠ[𝓝 0] (P ∘ g)):f=ᶠ[𝓝 0] g:=by
  obtain ⟨e,hy,pe⟩:=loc ⟨y,yl⟩ yc
  obtain ⟨O,op,sub⟩:=isOpen_induced_iff.mp e.open_source
  have yo:y∈O:=by change (⟨y,yl⟩:L)∈Subtype.val ⁻¹' O; rwa [sub]
  filter_upwards [cf (op.mem_nhds yo),cg (op.mem_nhds yo),fl,gl,eq] with t ft gt lf lg E
  refine congrArg Subtype.val (e.injOn (x₁:=(⟨f t,lf⟩:L)) (x₂:=(⟨g t,lg⟩:L)) ?_ ?_ ?_)
  · rw [←sub];exact ft
  · rw [←sub];exact gt
  · change P (f t)=P (g t) at E
    exact (congrFun pe (⟨f t,lf⟩:L)).symm.trans (E.trans (congrFun pe (⟨g t,lg⟩:L)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_local_projection_germ
