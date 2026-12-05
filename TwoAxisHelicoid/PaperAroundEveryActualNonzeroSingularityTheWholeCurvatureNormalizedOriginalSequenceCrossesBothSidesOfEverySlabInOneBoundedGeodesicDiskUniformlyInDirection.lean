import TwoAxisHelicoid.PaperEveryOriginalMaterialSequenceAtANonzeroGenuineSingularityProducesAProperlyEmbeddedNonflatWholePointedMinimalPlane
import TwoAxisHelicoid.PaperUniformDirectionalExcursionsOfPointedMinimalLimitsTransferToTheEntireOriginalSequenceInsideOneBoundedGeodesicParameterDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- For a sequence selected from the original unsymmetrized punctured torus, one bounded geodesic parameter disk contains genuine material above and below any fixed slab simultaneously in all directions for every sufficiently large index. -/
theorem every_nonzero_singularity_admits_a_genuine_pointed_curvature_sequence_whose_original_bounded_geodesic_disks_cross_every_translated_plane_uniformly_in_direction
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃w:s.carrier,a i • coordinateToEuclidean (s.position w)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) w)
    (p:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(ι:ℕ→ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ),Tendsto ι atTop atTop ∧
      Tendsto (fun j=>a (ι j) • X (q j)) atTop (𝓝 z) ∧
      (∀j,HasShortPhysicalPath (fun v=>a (ι j) • X v) (p (ι j)) (q j) (1/((j:ℝ)+1))) ∧
      Tendsto (fun j=>b j/a (ι j)) atTop atTop ∧
      let Y:=fun j (v:s.carrier)=>b j • (s.position v-s.position (q j))
      let Z:=fun j (v:s.carrier)=>b j • (X v-X (q j))
      (∀j,0<b j ∧ surfaceCurvatureScale (Y j) (q j)=1) ∧
      (∀R>0,∀ᶠ j in atTop,∀v:s.carrier,‖Z j v‖<R → surfaceCurvatureScale (Y j) v≤2) ∧
      ∀H:ℝ,∃k:ℕ,∀ᶠ j in atTop,∀n:E3,‖n‖=1→∃u v:ℂ,‖u‖<(k:ℝ) ∧ ‖v‖<(k:ℝ) ∧
        inner ℝ (s.pointedPhysicalExponential (q j) (b j) u) n < -H ∧ H < inner ℝ (s.pointedPhysicalExponential (q j) (b j) v) n:=by
  intro X
  obtain ⟨ι,q,b,it,qz,path,grow,unit,cur,all⟩:=every_original_material_sequence_at_a_nonzero_genuine_singularity_produces_a_properly_embedded_entire_nonflat_pointed_minimal_plane s ap shr z nz sing p hit
  refine ⟨ι,q,b,it,qz,path,grow,?_⟩
  intro Y Z
  refine ⟨unit,cur,?_⟩
  intro H
  apply an_increasing_family_of_windows_eventually_sufficient_at_each_free_ultrafilter_is_sufficient_on_the_whole_sequence
  · intro j k K sub h n un
    obtain ⟨u,v,uk,vk,lw,hi⟩:=h n un
    exact ⟨u,v,uk.trans_le (by exact_mod_cast sub),vk.trans_le (by exact_mod_cast sub),lw,hi⟩
  · intro l finer
    obtain ⟨F,⟨A⟩,proper,_,_,zero,lim,_,_,side⟩:=all l finer
    exact simultaneous_original_excursions_from_a_whole_pointed_geodesic_plane A proper zero side lim H
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_singularity_admits_a_genuine_pointed_curvature_sequence_whose_original_bounded_geodesic_disks_cross_every_translated_plane_uniformly_in_direction
