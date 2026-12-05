import TwoAxisHelicoid.PaperEverySubsequenceRetainsDeepOuterPlane
import TwoAxisHelicoid.PaperAllLeavesInOuterHalfspaceAreWholeParallelPlanes
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace
/-- For each exterior compact region the unoriented normals of every original
point converge to the same axis along the full sequence of physical scales. -/
theorem physical_outer_cap_forces_full_sequence_uniform_gauss_direction
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀x:E3,inner ℝ x n=1→
      (∃δ>0,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,dist (a i • X q) x<δ→surfaceCurvatureScale (fun w=>a i • s.position w) q≤C) ∧
      ∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ i:ℕ in atTop,∃q:s.carrier,dist (a i • X q) x<ρ ∧ (‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε))→
    (∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,dist (a i • X q) x<r→surfaceCurvatureScale (fun w=>a i • s.position w) q<η)→
    ∀K:Set E3,IsCompact K→(∀x∈K,1≤ inner ℝ x n)→∀ε>0,∀ᶠ i:ℕ in atTop,∀q:s.carrier,
       a i • X q∈K→‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε:=by
  intro X planes cap K ck outer ε ep
  by_contra missing
  have bad(k:ℕ):∃i:ℕ,k≤ i ∧ ∃q:s.carrier,a i • X q∈K ∧ ¬(‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε):=by
    by_contra! none
    apply missing
    filter_upwards [eventually_ge_atTop k] with i large q inK
    exact none i large q inK
  choose f large q inK fails using bad
  have grow:Tendsto f atTop atTop:=tendsto_atTop_mono large tendsto_id
  obtain ⟨x,xK,g,mono,hit⟩:=ck.tendsto_subseq inK
  let h:=f ∘ g
  have hg:Tendsto h atTop atTop:=grow.comp mono.tendsto_atTop
  have current:=extract_raw_regular_offset_plane_from_physical_data s normal (a ∘ h) (fun i=>ap _) (sh.comp hg) unit
  obtain ⟨k,inc,B,below,curv⟩:=current (by
    intro y eq
    obtain ⟨⟨t,tp,C,bd⟩,approach⟩:=planes y eq
    exact ⟨⟨t,tp,C,hg.eventually bd⟩,fun ρ δ pp dp=>hg.eventually (approach ρ δ pp dp)⟩) (by
    intro y gt
    obtain ⟨t,tp,small⟩:=cap y gt
    exact ⟨t,tp,fun η ep=>hg.eventually (small η ep)⟩)
  let w:=fun i=>q (g (k i))
  have marking:Tendsto (fun i=>((a ∘ h) ∘ k) i • X (w i)) atTop (𝓝 x):=hit.comp inc.tendsto_atTop
  have xl:x∈B.L:=by
    by_contra out
    obtain ⟨V,nb,away⟩:=B.outside x out
    obtain ⟨i,inside,avoid⟩:=((marking.eventually nb).and away).exists
    exact avoid (w i) inside
  have xr:x∈B.L \ B.P:=⟨xl,fun pin=>(outer x xK).not_gt (below x pin)⟩
  have tang:∀v∈B.atlas.tangentPlane x,inner ℝ (coordinateToEuclidean v) n=0:=by
    rcases eq_or_lt_of_le (outer x xK) with atPlane|above
    · exact B.flat.2.2.2 x xr atPlane.symm x (B.atlas.mem_leaf_self x)
    · have sector:=B.every_leaf_above_is_a_full_parallel_plane unit normal below curv x xl above
      have constant:B.atlas.leaf x⊆{z:E3|innerSL ℝ n z=inner ℝ x n}:=by
        intro z inLeaf
        exact (real_inner_comm z n).trans ((Set.ext_iff.mp sector z).mp inLeaf)
      have T:=B.atlas.leaf_tangent_of_constant_height xr (innerSL ℝ n) constant x (B.atlas.mem_leaf_self x)
      exact fun v hv=>(real_inner_comm _ _).trans (T v hv)
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let v:=euclideanUnitChartNormal (B.atlas.patches x xr).position 0
  have sign:n=v ∨ n= -v:=B.atlas.given_normal_eq_chart_sign xr unit tang
  obtain ⟨t,tp,control⟩:=raw_uniform_nearby_unoriented_normals B.finer B.atlas xr B.regular B.hits B.outside (N ∘ X) un orth ep
  obtain ⟨i,good,near⟩:=(control.and (B.finer (marking.eventually (ball_mem_nhds x tp)))).exists
  have small:‖N (X (w i))-v‖<ε ∨ ‖N (X (w i))+v‖<ε:=good (w i) near
  apply fails (g (k i))
  change ‖N (X (w i))-n‖<ε ∨ ‖N (X (w i))+n‖<ε
  rcases sign with plus|minus
  · rw [plus];exact small
  · rw [minus,sub_neg_eq_add,←sub_eq_add_neg];exact small.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_outer_cap_forces_full_sequence_uniform_gauss_direction
