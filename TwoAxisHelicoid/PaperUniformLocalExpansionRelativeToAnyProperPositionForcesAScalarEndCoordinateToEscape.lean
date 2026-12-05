import TwoAxisHelicoid.PaperAUniformlyExpandingEndPrimitiveHasLocalInverseChartsWithControlledOriginalPhysicalSpeed
import Mathlib.Topology.TietzeExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- A scalar coordinate on one end of a properly positioned connected
manifold escapes when it uniformly dominates the original differential
outside a compact set. Neither properness nor a global extension of the
given scalar coordinate is assumed. -/
theorem a_uniformly_expanding_end_coordinate_on_a_properly_positioned_surface_escapes
    {M V:Type*} [TopologicalSpace M] [T2Space M] [NormalSpace M] [PreconnectedSpace M]
    [Nonempty M] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (X:M→V) (proper:IsProperMap X) (W:M→ℂ) {K:Set M} (compact:IsCompact K)
    (cw:ContinuousOn W Kᶜ) {C:ℝ} (cp:0≤C)
    (charts:∀p∉K, ∃ e:OpenPartialHomeomorph M ℂ, p∈e.source ∧
      ContDiffAt ℝ 1 (X ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (X ∘ e.symm) (e p)) ∧
      ContDiffAt ℝ 1 (W ∘ e.symm) (e p) ∧ ∀v:ℂ, ‖fderiv ℝ (X ∘ e.symm) (e p) v‖≤C*‖fderiv ℝ (W ∘ e.symm) (e p) v‖):
    Tendsto (fun p=>‖W p‖) (cocompact M) atTop := by
  obtain ⟨A,bound⟩:=(compact.image proper.continuous.norm).bddAbove
  let p₀:M:=Classical.choice inferInstance
  let R:=max A ‖X p₀‖+1
  have rp:0≤R:=by dsimp [R];linarith [norm_nonneg (X p₀),le_max_right A ‖X p₀‖]
  let U:={p:M | R<‖X p‖}
  let V₀:={p:M|R≤‖X p‖}
  have op:IsOpen U:=isOpen_lt continuous_const proper.continuous.norm
  have cl:IsClosed V₀:=isClosed_le continuous_const proper.continuous.norm
  have ext0:V₀⊆Kᶜ:=by
    intro p h k
    have b:‖X p‖≤A:=bound (mem_image_of_mem _ k)
    change max A ‖X p₀‖+1≤‖X p‖ at h
    linarith only [le_max_left A ‖X p₀‖,b,h]
  have small:U⊆V₀:=fun p h=>(show R<‖X p‖ from h).le
  let w:C(V₀,ℂ):=⟨_,continuousOn_iff_continuous_domRestrict.mp (cw.mono ext0)⟩
  obtain ⟨G,agree⟩:=w.exists_restrict_eq cl
  have eq (q:M) (h:q∈V₀):G q=W q:=DFunLike.congr_fun agree ⟨q,h⟩
  have disks (p:M) (hp:p∈U): (∃ b:OpenPartialHomeomorph M ℂ,p∈b.source ∧ EqOn G b b.source) ∧
      ∃r>0,∃D:PhysicalProjectionInverseDisk G X U (C+1) p r,∀ᶠ y in 𝓝 p,D.sectionMap (G y)=y := by
    obtain ⟨e,ep,dx,inj,dw,speed⟩:=charts p (ext0 (small hp))
    have near : (G ∘ e.symm) =ᶠ[𝓝 (e p)] (W ∘ e.symm) := by
      have hit:e.symm (e p)∈U:=by rwa [e.left_inv ep]
      filter_upwards [(e.continuousAt_symm (e.map_source ep)).eventually (op.mem_nhds hit)] with z hz
      exact eq _ (small hz)
    exact expanding_complex_end_projection_has_locally_controlled_physical_inverses X G e ep op hp cp dx inj (dw.congr_of_eventuallyEq near)
      (fun v=>by rw [near.fderiv_eq (𝕜:=ℝ)];exact speed v)
  have away:p₀∉U:=by
    change ¬ max A ‖X p₀‖+1<‖X p₀‖
    linarith [le_max_right A ‖X p₀‖]
  have core:=proper.isCompact_preimage (isCompact_closedBall (0:V) R)
  obtain ⟨D,bd⟩:=(core.image G.continuous.norm).bddAbove
  let B:=max R D
  have bp:0≤B:=rp.trans (le_max_left _ _)
  have est:=physical_projection_is_coercive_from_end_inverse_disks (G:M→ℂ) X G.continuous proper op away
    (local_homeomorph_on_open_domain op (IsLocalHomeomorphOn.mk _ _ (fun p h=>(disks p h).1))) bp
    (show 0≤C+1 by linarith) (fun p outside=>by
      have low:‖X p‖≤R:=le_of_not_gt outside
      exact ⟨low.trans (le_max_left _ _),(bd (mem_image_of_mem _ (show p∈X ⁻¹' closedBall 0 R from mem_closedBall_zero_iff.mpr low))).trans (le_max_right _ _)⟩)
    (fun p h=>(disks p h).2)
  have xesc:Tendsto (fun p=>‖X p‖) (cocompact M) atTop:=by
    refine tendsto_atTop.mpr fun t=>?_ 
    filter_upwards [(proper.isCompact_preimage (isCompact_closedBall (0:V) t)).compl_mem_cocompact] with p outside
    exact (lt_of_not_ge (fun h=>outside (show p∈X ⁻¹' closedBall 0 t from mem_closedBall_zero_iff.mpr h))).le
  refine tendsto_atTop.mpr fun t=>?_
  filter_upwards [xesc.eventually_gt_atTop R,xesc.eventually_gt_atTop (B+(C+1)*(B+t))] with p h far
  rw [←eq p (small h)]
  by_contra! low
  have limit:=mul_le_mul_of_nonneg_left (add_le_add_right low.le B) (show 0≤C+1 by linarith)
  exact far.not_ge ((est p).trans (add_le_add_right limit B))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_uniformly_expanding_end_coordinate_on_a_properly_positioned_surface_escapes
