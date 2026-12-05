import TwoAxisHelicoid.PaperSparseExactSphereCountsOnUncountablyManyParallelPlanesFillTheSpecifiedOriginalEnd
import TwoAxisHelicoid.PaperDivergingDistinctPhysicalLabelsHaveOneConcentrationPointOnTheSameUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- For a fixed real physical level, arbitrary large component counts
on all distant spheres concentrate at one point of its own equator on
the original prescribed filter. The proof also allows compact components
elsewhere in the same physical plane. -/
theorem diverging_counts_of_whole_plane_components_concentrate_on_their_equator_on_each_scaling_ultrafilter
    {T:Type*}[TopologicalSpace T](X:T→E3)(proper:IsProperMap X)(op:∀p:T,IsOpen (connectedComponent p))
    (big:∀n:ℕ,∀ᶠ R:ℝ in atTop,(n:ℕ∞)<(connectedComponent '' {p:T|‖X p‖=R}).encard)
    (H:E3→L[ℝ]ℝ)(c:ℝ)(level:∀p:T,H (X p)=c){ι:Type*}(l:Ultrafilter ι)(r:ι→ℝ)
    (rp:∀i,0<r i)(esc:Tendsto r (l:Filter ι) atTop):
    ∃x:E3,‖x‖=1 ∧ H x=0 ∧ ∀U∈𝓝 x,
      Tendsto (fun i=>(connectedComponent '' {p:T|‖X p‖=r i ∧ (r i)⁻¹ • X p∈U}).ncard) (l:Filter ι) atTop:=by
  classical
  have fin(R:ℝ):(connectedComponent '' {p:T|‖X p‖=R}).Finite:=by
    apply a_compact_set_meets_only_finitely_many_open_connected_components _ _ op
    have cut:{p:T|‖X p‖=R}=X ⁻¹' sphere (0:E3) R:=by ext p;exact mem_sphere_zero_iff_norm.symm
    rw [cut]
    exact proper.isCompact_preimage (isCompact_sphere _ _)
  have diverge:Tendsto (fun R=>(connectedComponent '' {p:T|‖X p‖=R}).ncard) atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [big m] with R bound
    rw [←(fin R).cast_ncard_eq] at bound
    exact (by exact_mod_cast bound : m < (connectedComponent '' {p:T|‖X p‖=R}).ncard).le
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
  let d:=|H x|/2
  have dp:0<d:=half_pos (abs_pos.mpr nz)
  let U: Set E3:={v|d< |H v|}
  have un:U∈𝓝 x:=(isOpen_lt continuous_const H.continuous.abs).mem_nhds (half_lt_self (abs_pos.mpr nz))
  have ht:Tendsto (fun i=>(r i)⁻¹*c) (l:Filter ι) (𝓝 0):=by simpa using (tendsto_inv_atTop_zero.comp esc).mul (tendsto_const_nhds (x:=c))
  have ha:Tendsto (fun i=>|(r i)⁻¹*c|) (l:Filter ι) (𝓝 0):=by simpa only [abs_zero] using ht.abs
  obtain ⟨i,size,small⟩:=((localCount U un).eventually_gt_atTop 0 |>.and (ha.eventually (gt_mem_nhds dp))).exists
  have ne:(labels i U).Nonempty:=by
    by_contra no
    have empty:=Set.not_nonempty_iff_eq_empty.mp no
    simp only [empty,ncard_empty,lt_irrefl] at size
  obtain ⟨_,p,⟨_,pu⟩,_⟩:=ne
  change d< |H ((r i)⁻¹ • X p)| at pu
  rw [map_smul,level,smul_eq_mul] at pu
  exact (lt_asymm pu small)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.diverging_counts_of_whole_plane_components_concentrate_on_their_equator_on_each_scaling_ultrafilter

