import TwoAxisHelicoid.PaperInEveryBoundedWindowOfARemoteSecondaryMagnificationEachExactAffineLevelThroughEveryActualMarkInEveryMovingDirectionExitsEveryCompactSubregionInThatVerySameOriginalLevelComponent
import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

private theorem closed_incidence_of_converging_parameters_persists_on_a_material_set_trace
    {I A B:Type*}[TopologicalSpace A][TopologicalSpace B](l:Ultrafilter I)
    {P:Set (A × B)}(cl:IsClosed P){u:I→A}{v:A}(cv:Tendsto u (l:Filter I) (𝓝 v))
    {T:I→Set B}(all:∀ᶠ i in (l:Filter I),∀z∈T i,(u i,z)∈P){y:B}(yt:y∈materialSetTrace l T):
    (v,y)∈P := by
  by_contra h
  have nb:Pᶜ∈𝓝 (v,y):=cl.isOpen_compl.mem_nhds h
  rw [nhds_prod_eq] at nb
  obtain ⟨U,un,V,vn,sub⟩:=Filter.mem_prod_iff.mp nb
  have par:∀ᶠ i in (l:Filter I),u i∈U:=cv un
  obtain ⟨i,ui,valid,z,zt,zv⟩:=(par.and (all.and (yt V vn))).exists
  exact sub ⟨ui,zv⟩ (valid z zt)

/-- The selected original mark and directions can vary with every index.
The limiting continuum is exactly the trace of the same clipped original
components on that ultrafilter. All its points lie in the exact limiting
plane, and one of them meets the frontier of the chosen compact window. -/
theorem the_same_exact_original_height_components_through_any_remote_secondary_material_sequence_have_a_compact_connected_trace_reaching_the_frontier_at_the_limiting_height
    (s:PaperSurface){l:Ultrafilter ℕ}{p q:ℕ→s.carrier}{a t:ℕ→ℝ}(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0)){w:E3}(nz:w≠0):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t i) v)
    let L:=materialSetTrace l (fun i=>range (Z i))
    Tendsto o (l:Filter ℕ) (𝓝 w) → ∀{x:E3},Tendsto (fun i=>Z i (q i)) (l:Filter ℕ) (𝓝 x) →
    ∀{m:ℕ→E3}{u:E3},Tendsto m (l:Filter ℕ) (𝓝 u) → (∀ᶠ i in (l:Filter ℕ),‖m i‖=1) →
    ∀{V:Set E3},IsCompact V → V∈𝓝 x →
    let C:=fun i=>connectedComponentIn ({v:s.carrier|inner ℝ (m i) (Z i v)=inner ℝ (m i) (Z i (q i))}∩(Z i) ⁻¹' V) (q i)
    let W:=materialSetTrace l (fun i=>(Z i) '' (C i))
    IsCompact W ∧ IsConnected W ∧ x∈W ∧ (W∩frontier V).Nonempty ∧
      W⊆L∩V∩{y:E3|inner ℝ u y=inner ℝ u x} := by
  intro o Z L here x lim m u dir units V vc near C W
  let T:=fun i=>(Z i) '' (C i)
  have current:∀ᶠ i in (l:Filter ℕ),Z i (q i)∈V:=lim near
  have prop(i:ℕ){v:s.carrier}(hv:v∈C i):inner ℝ (m i) (Z i v)=inner ℝ (m i) (Z i (q i)) ∧ Z i v∈V:=connectedComponentIn_subset ({v:s.carrier|inner ℝ (m i) (Z i v)=inner ℝ (m i) (Z i (q i))} ∩ (Z i) ⁻¹' V) (q i) hv
  have sub(i:ℕ):T i⊆V:=by rintro _ ⟨v,cv,rfl⟩;exact (prop i cv).2
  have conn(i:ℕ):IsPreconnected (T i):=by
    have cz:Continuous (Z i):=coordinateToEuclidean.continuous.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (div_pos (ap i) (tp i))).continuous
    exact isPreconnected_connectedComponentIn.image _ cz.continuousOn
  have inW:x∈W:=materialSetTrace_contains_marked_limit (current.mono (fun i hit=>⟨q i,mem_connectedComponentIn ⟨rfl,hit⟩,rfl⟩)) lim
  have all(Wy:E3)(wy:Wy∈W):Wy∈L∩V∩{y:E3|inner ℝ u y=inner ℝ u x}:=by
    have inside:Wy∈V:=by
      by_contra miss
      obtain ⟨i,z,zt,zout⟩:=(wy Vᶜ (vc.isClosed.isOpen_compl.mem_nhds miss)).exists
      exact zout (sub i zt)
    have ambient:Wy∈L:=by
      intro A An
      filter_upwards [wy A An] with i hit
      obtain ⟨z,⟨q',_,rfl⟩,zin⟩:=hit
      exact ⟨_,mem_range_self q',zin⟩
    let P:Set ((E3 × E3) × E3):={v|inner ℝ v.1.1 v.2=inner ℝ v.1.1 v.1.2}
    have cl:IsClosed P:=isClosed_eq ((continuous_fst.comp continuous_fst).inner continuous_snd) ((continuous_fst.comp continuous_fst).inner (continuous_snd.comp continuous_fst))
    have incidence:∀ᶠ i in (l:Filter ℕ),∀z∈T i,((m i,Z i (q i)),z)∈P:=by
      apply Eventually.of_forall
      rintro i _ ⟨v,cin,rfl⟩
      exact (prop i cin).1
    exact ⟨⟨ambient,inside⟩,closed_incidence_of_converging_parameters_persists_on_a_material_set_trace l cl (dir.prodMk_nhds lim) incidence wy⟩
  have hits:∀ᶠ i in (l:Filter ℕ),(T i∩frontier V).Nonempty:=by
    filter_upwards [all_exact_affine_levels_in_every_bounded_remote_secondary_window_exit_every_compact_subregion_in_their_own_clipped_original_material_component s ap tp az tz nz here vc,current,units] with i exits qi mu
    obtain ⟨v,vc',bd⟩:=exits V Subset.rfl vc (m i) mu (q i) qi
    exact ⟨Z i v,⟨v,vc',rfl⟩,bd⟩
  have bd:(W∩frontier V).Nonempty:=by
    by_contra missing
    have dis:Disjoint W (frontier V):=Set.disjoint_left.mpr (fun z zw zb=>missing ⟨z,zw,zb⟩)
    have fin:=vc.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans_eq vc.isClosed.closure_eq)
    obtain ⟨i,avoid,z,zt,zf⟩:=((actual_material_sets_eventually_avoid_compact_off_trace l T fin dis).and hits).exists
    exact Set.disjoint_left.mp avoid zt zf
  have closedW:IsClosed W:=materialSetTrace_closed _ _
  exact ⟨vc.of_isClosed_subset closedW (fun y wy=>(all y wy).1.2),⟨⟨x,inW⟩,materialSetTrace_preconnected_of_compact_confinement l T vc (Eventually.of_forall sub) (Eventually.of_forall conn)⟩,inW,bd,fun _=>all _⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_exact_original_height_components_through_any_remote_secondary_material_sequence_have_a_compact_connected_trace_reaching_the_frontier_at_the_limiting_height
