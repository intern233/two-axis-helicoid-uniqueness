import TwoAxisHelicoid.PaperTheShellAroundAGenuineSingleSheetHasUniformFiniteGlobalComponentCountEvenAtCriticalHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- For a proper physical level with no compact components, each
global component entering a ball crosses its outer sphere. -/
theorem every_noncompact_proper_material_level_component_entering_a_ball_crosses_its_sphere
    {T:Type*}[TopologicalSpace T](X:T→E3)(pr:IsProperMap X)
    (free:∀p:T,¬IsCompact (connectedComponent p))(x:E3)(r:ℝ):
    connectedComponent '' {p:T|dist (X p) x<r}⊆connectedComponent '' {p:T|dist (X p) x=r}:=by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,qc,far⟩:∃q∈connectedComponent p,r<dist (X q) x:=by
    by_contra! small
    apply free p
    apply (pr.isCompact_preimage (isCompact_closedBall x r)).of_isClosed_subset isClosed_connectedComponent
    exact fun q hq=>mem_closedBall.mpr (small q hq)
  let f:=fun p:T=>dist (X p) x
  have cf:Continuous f:=pr.continuous.dist continuous_const
  obtain ⟨v,vc,hit⟩:=isPreconnected_connectedComponent.intermediate_value (mem_connectedComponent (x:=p)) qc cf.continuousOn
    (show r∈Icc (f p) (f q) from ⟨le_of_lt hp,far.le⟩)
  exact ⟨v,hit,(connectedComponent_eq vc).symm⟩

/-- Diverging labels in every physical neighborhood are incompatible
with a uniformly bounded exact shell count on the same scale filter. -/
theorem all_neighborhood_component_count_divergence_excludes_any_uniform_finite_shell
    {T:Type*}[TopologicalSpace T](X:T→E3)(pr:IsProperMap X)(free:∀p:T,¬IsCompact (connectedComponent p))
    {ι:Type*}(l:Filter ι)[l.NeBot](a:ι→ℝ)(ap:∀i,0<a i)(x:E3)
    (many:∀U∈𝓝 x,Tendsto (fun i=>(connectedComponent '' {p:T|‖X p‖=(a i)⁻¹ ∧ a i • X p∈U}).ncard) l atTop):
    ¬∃r:ℝ,0<r ∧ ∃n:ℕ,∀ᶠ i in l,
      let seen:=connectedComponent '' {p:T|dist (a i • X p) x=r};seen.Finite ∧ seen.ncard≤n:=by
  rintro ⟨r,rp,n,bound⟩
  obtain ⟨i,small,large⟩:=(bound.and ((many _ (ball_mem_nhds x rp)).eventually_gt_atTop n)).exists
  have pr':IsProperMap (fun p=>a i • X p):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp pr
  have sub:=every_noncompact_proper_material_level_component_entering_a_ball_crosses_its_sphere _ pr' free x r
  exact large.not_ge ((ncard_le_ncard ((image_mono (show {p:T|‖X p‖=(a i)⁻¹ ∧ a i • X p∈ball x r}⊆
    {p:T|dist (a i • X p) x<r} from fun _ h=>h.2)).trans sub) small.1).trans small.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_noncompact_proper_material_level_component_entering_a_ball_crosses_its_sphere
#print axioms TwoAxisHelicoid.Paper.all_neighborhood_component_count_divergence_excludes_any_uniform_finite_shell
