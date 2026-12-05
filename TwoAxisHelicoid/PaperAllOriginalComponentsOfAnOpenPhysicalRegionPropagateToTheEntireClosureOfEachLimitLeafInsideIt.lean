import TwoAxisHelicoid.PaperAConvergingOriginalLabelCanVaryWithTheDilationIndex
import TwoAxisHelicoid.PaperAnyFiniteOriginalConjugateHeightOnARegularPlanePropagatesToItsEntireClosure

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- An index-dependent observation which is constant on each actual
connected component of the inverse image of an open spatial region
propagates along the entire closure of every genuine leaf contained there. -/
theorem actual_original_component_labels_in_an_open_physical_region_propagate_to_the_whole_leaf_closure
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {O:Set E3}(op:IsOpen O){x:E3}(xr:x∈L \ S)(sub:A.leaf x⊆O)
    {G:Type*}[PseudoMetricSpace G](D:ℕ→s.carrier→G)(u:G):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    (∀i p q,q∈connectedComponentIn ((X i) ⁻¹' O) p→D i p=D i q)→
    (∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x) ∧ Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u))→
    ∀y∈closure (A.leaf x),∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y) ∧ Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u):=by
  intro X constant first
  let _ : Nonempty s.carrier:=by obtain ⟨q,_⟩:=first;exact ⟨q 0⟩
  let B:Set E3:={v|∃q:ℕ→s.carrier,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 v) ∧ Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u)}
  have closed:IsClosed B:=positions_with_a_fixed_limit_of_index_dependent_observations_are_closed l finer X D u
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeaf_pathConnected xr
  let T:Set (IntrinsicBlowdownLeaf A x):={q|q.position∈B}
  have closedT:IsClosed T:=closed.preimage (A.intrinsicLeaf_position_continuous xr)
  have opened:IsOpen T:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v init
    obtain ⟨p,cv,lv⟩:=init
    have rr:=A.leaf_subset_regular xr v.mem_leaf
    obtain ⟨V,nb,kb,bdd⟩:=regular v.position rr.2
    obtain ⟨Q,base,qc⟩:=paper_regular_limit_patch_along_ultrafilter s l finer a A.positive p cv nb kb bdd (hits v.position rr.1) outside
    have at0:Tendsto (fun i=>D i (Q.parameter i 0)) (l:Filter ℕ) (𝓝 u):=lv.congr' (base.mono fun i ei=>congrArg (D i) ei.symm)
    obtain ⟨ρ,rp,within⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds (sub v.mem_leaf))
    obtain ⟨δ,_,dp,small,_,arc⟩:=Q.original_radial_subpaths_in_ball rp
    obtain ⟨t,tp,_,_,inside⟩:=A.leaf_contains_patch_nbhd xr v.mem_leaf Q
    let e:=min δ t
    have ep:0<e:=lt_min dp tp
    have es:ball (0:ℂ) e⊆ball 0 (1/4096):=ball_subset_ball ((min_le_left _ _).trans small.le)
    have eo:=A.intrinsicLeaf_open_patch xr Q (isOpen_ball (x:=(0:ℂ)) (ε:=e)) es (fun z hz=>(inside z (ball_subset_ball (min_le_right _ _) hz)).1)
    apply mem_of_superset (eo.mem_nhds (show v∈_ from ⟨0,mem_ball_self ep,Q.center⟩))
    rintro w ⟨z,hz,eq⟩
    change w.position∈B
    rw [←eq]
    refine ⟨fun i=>Q.parameter i z,?_,at0.congr' (arc.mono ?_)⟩
    · simpa only [X,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (es hz))
    · intro i ar
      let K:=Q.parameter i '' ball (0:ℂ) e
      have pre:IsPreconnected K:=(convex_ball (0:ℂ) e).isPreconnected.image _ ((qc i).mono es)
      have fits:K⊆(X i) ⁻¹' O:=by
        rintro _ ⟨v',hv,rfl⟩
        apply within
        change a i • coordinateToEuclidean (s.position (Q.parameter i v'))∈ball _ ρ
        simpa only [one_smul] using (ar v' (ball_subset_ball (min_le_left _ _) hv) 1 ⟨zero_le_one,le_rfl⟩).1
      exact constant i _ _ (pre.subset_connectedComponentIn (mem_image_of_mem _ (mem_ball_self ep)) fits (mem_image_of_mem _ hz))
  have all:T=univ:=(show IsClopen T from ⟨closedT,opened⟩).eq_univ ⟨⟨x,A.mem_leaf_self x⟩,first⟩
  apply closure_minimal _ closed
  intro y hy
  exact (show (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)∈T from all ▸ mem_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_original_component_labels_in_an_open_physical_region_propagate_to_the_whole_leaf_closure
