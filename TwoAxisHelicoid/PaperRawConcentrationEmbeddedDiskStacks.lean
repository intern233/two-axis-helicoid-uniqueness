import TwoAxisHelicoid.PaperOrderedDiskMaterialEmbeddings
import TwoAxisHelicoid.PaperRawConcentrationPlaneFoliation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- When the actual original conformal puncture cannot be filled, every disk in every
concentration plane away from the singular locus carries all finite multiplicities of
pairwise disjoint embedded material disks, with arbitrarily small uniform C¹ norm. -/
theorem raw_no_conformal_fill_concentration_has_arbitrarily_many_embedded_flat_disks
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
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
  obtain ⟨n,T,unit,cl,central,mass,fibers,planes⟩:=raw_no_conformal_fill_forces_complete_parallel_concentration_planes s hs normal hS no finer shrinks A iso regular hits outside
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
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
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_concentration_has_arbitrarily_many_embedded_flat_disks
