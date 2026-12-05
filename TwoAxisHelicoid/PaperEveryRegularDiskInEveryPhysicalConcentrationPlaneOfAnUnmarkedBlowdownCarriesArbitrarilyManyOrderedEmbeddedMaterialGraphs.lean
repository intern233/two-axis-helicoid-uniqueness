import TwoAxisHelicoid.PaperTheCentralPlaneAndEveryPhysicalConcentrationLevelOfEveryUnmarkedBlowdownHaveUnboundedGenuineMaterialMultiplicity
import TwoAxisHelicoid.PaperOrderedDiskMaterialEmbeddings
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Every disk with a slightly larger singularity-free concentric disk in a
physical concentration level, including the central level, supports any
prescribed finite number of disjoint ordered embedded original graphs with
arbitrarily small uniform height and first derivative. -/
theorem every_regular_concentration_disk_of_an_arbitrary_original_blowdown_carries_arbitrarily_many_ordered_disjoint_embedded_original_graphs
    (s:PaperSurface)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (blow:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,∃unit:‖n‖=1,∃T:Set ℝ,IsClosed T ∧ 0∈T ∧
      areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)={y:E3|inner ℝ y n∈T} ∧
      let E:=normalReferencePlaneCoordinates unit
      let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
      ∀y:E3,inner ℝ y n∈T→∀r>0,∀R>r,(∀w∈ball (0:ℂ) R,y+J w∉P)→
        ∀ε>0,∀k:ℕ,∀ᶠ i in (l:Filter ℕ),∃u:Fin k→ℂ→ℝ,∃f:Fin k→ℂ→s.carrier,
          (∀q,ContDiffOn ℝ ∞ (u q) (ball 0 r) ∧ IsEmbedding (fun w:ball (0:ℂ) r=>f q w)) ∧
          Pairwise (fun q p=>Disjoint (f q '' ball 0 r) (f p '' ball 0 r)) ∧
          ∀w∈ball (0:ℂ) r,StrictMono (fun q=>u q w) ∧ ∀q,|u q w|+‖fderiv ℝ (u q) w‖<ε ∧
             a i • coordinateToEuclidean (s.position (f q w))=y+J w+u q w • n:=by
  obtain ⟨n,T,unit,cl,central,mass,_,fibers,planes⟩:=every_actual_blowdown_of_an_arbitrary_original_surface_has_a_central_plane_of_unbounded_material_multiplicity_and_closed_parallel_concentration_levels s finer shrinks A blow regular hits outside
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let E:=normalReferencePlaneCoordinates unit
  let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨n,unit,T,cl,central,mass,?_⟩
  dsimp only
  intro y hy r rp R big avoid ε ep k
  have z0:(0:ℂ)∈ball (0:ℂ) R:=mem_ball_self (rp.trans big)
  have out:y∉P:=by simpa only [map_zero,add_zero] using avoid 0 z0
  have many:=(fibers y out).mp hy
  have plane:=planes y hy out
  have flat(v:E3)(vp:v∈A.leaf y):inner ℝ v n=inner ℝ y n:=((Set.ext_iff.mp plane v).mp vp).1
  have domain(w:ℂ)(hw:w∈ball (0:ℂ) R):y+J w∈A.leaf y:=by
    apply (Set.ext_iff.mp plane _).mpr
    have zero:inner ℝ (J w) n=0:=(normalReferencePlane_mem n _).mp (E w).property
    exact ⟨by change inner ℝ (y+J w) n=_;rw [inner_add_left,zero,add_zero],avoid w hw⟩
  filter_upwards [A.unbounded_fiber_gives_actual_ordered_euclidean_disks nc uN orth finer regular hits outside many.choose unit flat many r rp R big domain ε ep k] with i disks
  obtain ⟨u,f,cont,data⟩:=disks
  have mat:=ordered_normal_disk_sections_are_disjoint_embeddings
    (fun p:s.carrier=>a i • coordinateToEuclidean (s.position p))
    ((continuous_const_smul (a i)).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)) unit y u f
    (fun q=>(cont q).2) (fun w hw=>⟨(data w hw).1,fun q=>((data w hw).2 q).2⟩)
  exact ⟨u,f,fun q=>⟨(cont q).1,mat.1 q⟩,mat.2,data⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_concentration_disk_of_an_arbitrary_original_blowdown_carries_arbitrarily_many_ordered_disjoint_embedded_original_graphs
