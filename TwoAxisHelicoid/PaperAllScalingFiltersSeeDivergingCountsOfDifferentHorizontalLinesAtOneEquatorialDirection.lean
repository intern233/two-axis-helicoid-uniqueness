import TwoAxisHelicoid.PaperInfinitelyManyWholeProperSectionLinesForceDivergingCountsOnEveryExactSphere
import TwoAxisHelicoid.PaperDivergingDistinctPhysicalLabelsHaveOneConcentrationPointOnTheSameUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- For each prescribed sequence of expanding radii and prescribed
finer ultrafilter, one equatorial direction sees a divergent number of
different whole planar-section components at those *exact radii* in
every fixed spatial neighbourhood of the direction. -/
theorem infinitely_many_proper_lines_in_one_real_horizontal_section_concentrate_at_a_single_equatorial_direction_at_every_prescribed_scale
    {T:Type*}[TopologicalSpace T](X:T→E3)(proper:IsProperMap X)(op:∀p:T,IsOpen (connectedComponent p))
    (many:(range (connectedComponent:T→Set T)).Infinite)
    (line:∀p:T,∃e:ℝ≃ₜconnectedComponent p,IsProperMap (fun t=>X (e t).val))
    (c:ℝ)(level:∀p:T,X p 2=c){ι:Type*}(l:Ultrafilter ι)(r:ι→ℝ)
    (rp:∀i,0<r i)(esc:Tendsto r (l:Filter ι) atTop):
    ∃x:E3,‖x‖=1 ∧ x 2=0 ∧ ∀U∈𝓝 x,
      Tendsto (fun i=>(connectedComponent '' {p:T|‖X p‖=r i ∧ (r i)⁻¹ • X p∈U}).ncard) (l:Filter ι) atTop:=by
  classical
  obtain ⟨fin,diverge⟩:=infinitely_many_proper_real_line_components_force_diverging_counts_on_every_sufficiently_large_exact_sphere X proper op many line
  let K:=sphere (0:E3) 1
  let labels:=fun (i:ι)(U:Set E3)=>connectedComponent '' {p:T|‖X p‖=r i ∧ (r i)⁻¹ • X p∈U}
  let recd:=fun (i:ι)(C:Set T)(x:E3)=>∃p:T,connectedComponent p=C ∧ ‖X p‖=r i ∧ (r i)⁻¹ • X p=x
  let seen:=fun (i:ι)(U:Set E3)=>{C:Set T|∃x∈K,x∈U ∧ recd i C x}
  have equal(i:ι)(U:Set E3):seen i U=labels i U:=by
    ext C
    constructor
    · rintro ⟨_,_,xu,p,cc,rad,rfl⟩
      exact ⟨p,⟨rad,xu⟩,cc⟩
    · rintro ⟨p,⟨rad,xu⟩,rfl⟩
      refine ⟨(r i)⁻¹ • X p,mem_sphere_zero_iff_norm.mpr ?_,xu,p,rfl,rad,rfl⟩
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (rp i)).le,rad,inv_mul_cancel₀ (rp i).ne']
  have whole(i:ι):seen i univ=connectedComponent '' {p:T|‖X p‖=r i}:=by rw [equal];simp [labels]
  obtain ⟨x,xk,focus⟩:=an_unbounded_number_of_distinct_labels_on_a_compact_set_concentrates_at_one_point_on_the_same_ultrafilter l K (isCompact_sphere _ _) recd
    (fun i=>by change (seen i univ).Finite;rw [whole];exact fin (r i)) (by
      change Tendsto (fun i=>(seen i univ).ncard) (l:Filter ι) atTop
      simp only [whole]
      exact diverge.comp esc)
  have localCount(U:Set E3)(near:U∈𝓝 x):Tendsto (fun i=>(labels i U).ncard) (l:Filter ι) atTop:=by
    have h:Tendsto (fun i=>(seen i U).ncard) (l:Filter ι) atTop:=focus U near
    simpa only [equal] using h
  refine ⟨x,mem_sphere_zero_iff_norm.mp xk,?_,localCount⟩
  by_contra nz
  let d:=|x 2|/2
  have dp:0<d:=half_pos (abs_pos.mpr nz)
  let U: Set E3:={v|d< |v 2|}
  have un:U∈𝓝 x:=(isOpen_lt continuous_const ((_root_.PiLp.continuous_apply 2 _ 2).abs)).mem_nhds (half_lt_self (abs_pos.mpr nz))
  have ht:Tendsto (fun i=>(r i)⁻¹*c) (l:Filter ι) (𝓝 0):=by simpa using (tendsto_inv_atTop_zero.comp esc).mul (tendsto_const_nhds (x:=c))
  have ha:Tendsto (fun i=>|(r i)⁻¹*c|) (l:Filter ι) (𝓝 0):=by simpa only [abs_zero] using ht.abs
  obtain ⟨i,size,small⟩:=((localCount U un).eventually_gt_atTop 0 |>.and (ha.eventually (gt_mem_nhds dp))).exists
  have ne:(labels i U).Nonempty:=by
    by_contra no
    have empty:=Set.not_nonempty_iff_eq_empty.mp no
    simp only [empty,ncard_empty,lt_irrefl] at size
  obtain ⟨_,p,⟨_,pu⟩,_⟩:=ne
  change d< |(r i)⁻¹*X p 2| at pu
  rw [level] at pu
  exact (lt_asymm pu small)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.infinitely_many_proper_lines_in_one_real_horizontal_section_concentrate_at_a_single_equatorial_direction_at_every_prescribed_scale
