import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology

/-- The uniform singular disk component connects *any* two actual
sequences converging along the same filter to the same nonzero raw
singularity inside any prescribed open spatial neighborhood. -/
theorem arbitrary_two_original_samples_at_a_nonzero_singularity_share_the_actual_component_of_every_neighborhood
    (s:PaperSurface){a:ℕ→ℝ}(pos:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){z:E3}(nz:z≠0)
    (blow:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    {O:Set E3}(near:O∈𝓝 z):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀(p q:ℕ→s.carrier),Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 z)→Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 z)→
      ∀ᶠ i in (l:Filter ℕ),q i∈connectedComponentIn ((X i) ⁻¹' O) (p i):=by
  intro X p q pc qc
  obtain ⟨r,rp,ballsub⟩:=Metric.mem_nhds_iff.mp near
  let R:=min r (‖z‖/2)
  have Rp:0<R:=lt_min rp (half_pos (norm_pos_iff.mpr nz))
  obtain ⟨ε,ep,_,disk⟩:=raw_singular_samples_in_one_original_disk
  have win:=finer (disk s pos sh z nz blow R Rp (min_le_right _ _))
  filter_upwards [win,pc.eventually (ball_mem_nhds z (mul_pos ep Rp)),qc.eventually (ball_mem_nhds z (mul_pos ep Rp))] with i hi pin qin
  obtain ⟨t,tr,k,_,_,all⟩:=hi
  have pk:=all (p i) (by simpa only [Function.comp_apply,map_smul] using (show X i (p i)∈ball z (ε*R) from pin))
  have qk:=all (q i) (by simpa only [Function.comp_apply,map_smul] using (show X i (q i)∈ball z (ε*R) from qin))
  let W:=connectedComponentIn ((X i) ⁻¹' ball z t) k
  have member(p':s.carrier)(h:p'∈W):X i p'∈ball z t:=connectedComponentIn_subset ((X i) ⁻¹' ball z t) k h
  have fit:W⊆(X i) ⁻¹' O:=fun p' hp=>ballsub (ball_subset_ball (tr.2.le.trans (min_le_left _ _)) (member p' hp))
  have enter(q':s.carrier)(h:q'∈connectedComponentIn ((coordinateToEuclidean ∘ fun q=>a i • s.position q) ⁻¹' ball z t) k):q'∈W:=by
    have eq:(coordinateToEuclidean ∘ fun q=>a i • s.position q)=X i:=by funext u;exact map_smul _ _ _
    rwa [eq] at h
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (enter _ pk) fit (enter _ qk)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrary_two_original_samples_at_a_nonzero_singularity_share_the_actual_component_of_every_neighborhood
