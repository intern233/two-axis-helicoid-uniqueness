import TwoAxisHelicoid.PaperAllOriginalComponentsOfAnOpenPhysicalRegionPropagateToTheEntireClosureOfEachLimitLeafInsideIt
import TwoAxisHelicoid.PaperAnyOriginalSamplesAndAnyTrueOriginalAxisSeedAtTheSameNonzeroSingularityShareTheActualOpenComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every actual material sample on a leaf joins the material component
of any marked sequence converging to a nonzero singular adherent point.
The connecting component stays inside the specified physical open set. -/
theorem original_samples_on_a_leaf_attach_inside_a_given_open_region_to_any_nonzero_singular_adherent_material_seed
    (s:PaperSurface){a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {O:Set E3}(op:IsOpen O){x:E3}(xr:x∈L \ S)(sub:A.leaf x⊆O){z:E3}(cl:z∈closure (A.leaf x))(zo:z∈O)(nz:z≠0)
    (blow:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀(p b:ℕ→s.carrier),Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 x)→Tendsto (fun i=>X i (b i)) (l:Filter ℕ) (𝓝 z)→
      ∀ᶠ i in (l:Filter ℕ),p i∈connectedComponentIn ((X i) ⁻¹' O) (b i):=by
  classical
  intro X p b pc bc
  let U:=fun i=>(X i) ⁻¹' O
  let C:=fun i=>connectedComponentIn (U i) (b i)
  let D:=fun i (q:s.carrier)=>if connectedComponentIn (U i) q=C i then (0:ℝ) else 1
  have pin:∀ᶠ i in (l:Filter ℕ),p i∈U i:=pc (op.mem_nhds (sub (A.mem_leaf_self x)))
  by_contra missing
  have no:∀ᶠ i in (l:Filter ℕ),p i∉C i:=Ultrafilter.eventually_not.mpr missing
  have one:∀ᶠ i in (l:Filter ℕ),D i (p i)=1:=(no.and pin).mono fun i ⟨hn,hi⟩=>by
    change (if connectedComponentIn (U i) (p i)=C i then (0:ℝ) else 1)=1
    have neq:connectedComponentIn (U i) (p i)≠C i:=by
      intro e;apply hn;rw [←e];exact mem_connectedComponentIn hi
    exact ite_eq_right neq
  have constant(i:ℕ)(v w:s.carrier)(hw:w∈connectedComponentIn (U i) v):D i v=D i w:=by
    dsimp [D];rw [connectedComponentIn_eq hw]
  obtain ⟨q,qz,qone⟩:=actual_original_component_labels_in_an_open_physical_region_propagate_to_the_whole_leaf_closure
    s finer A regular hits outside op xr sub D 1 constant ⟨p,pc,tendsto_const_nhds.congr' (one.mono fun i e=>e.symm)⟩ z cl
  have inC:=arbitrary_two_original_samples_at_a_nonzero_singularity_share_the_actual_component_of_every_neighborhood s A.positive sh finer nz blow (op.mem_nhds zo) b q bc qz
  have zero:∀ᶠ i in (l:Filter ℕ),D i (q i)=0:=inC.mono fun i h=>ite_eq_left (connectedComponentIn_eq h).symm
  have impossible:(1:ℝ)=0:=tendsto_nhds_unique qone (tendsto_const_nhds.congr' (zero.mono fun i e=>e.symm))
  norm_num at impossible
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_samples_on_a_leaf_attach_inside_a_given_open_region_to_any_nonzero_singular_adherent_material_seed
