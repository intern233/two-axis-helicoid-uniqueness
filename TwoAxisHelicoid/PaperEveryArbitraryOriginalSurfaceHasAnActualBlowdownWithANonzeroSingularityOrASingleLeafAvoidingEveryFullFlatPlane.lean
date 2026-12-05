import TwoAxisHelicoid.PaperSomeOriginalScaleSequenceForcesANonzeroSingularityOrDifferentRegularNormalLinesInEveryFurtherBlowdown
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
import TwoAxisHelicoid.PaperARegularLeafOfConstantPhysicalHeightFillsItsCompleteAffinePlaneAcrossAnyCountableSingularSlice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Apply the moving-axis obstruction to one actual extracted blowdown. Either
the fixed compact annulus contains a true nonzero singularity, or it meets a
regular leaf whose every point is single and avoids every genuine flat plane.
If the origin is the only singularity this leaf is nonplanar. -/
theorem every_original_surface_has_an_actual_blowdown_with_a_nonzero_singularity_or_an_entirely_single_leaf_avoiding_every_genuine_flat_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    ∃(a:ℕ→ℝ)(l:Ultrafilter ℕ)(S L:Set E3)(A:BlowdownRegularAtlas s a l S L),
      Tendsto a atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (0:E3)∈S ∧ S⊆L ∧
      (∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        B<surfaceCurvatureScale (fun q=>a i • s.position q) p) ∧
      (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
        surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) ∧
      (∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V) ∧
      (∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) ∧
      ∃m:E3,IsFlatBlowdownPlane A m 0 ∧
      ((∃x∈S,Real.exp (-1)≤‖x‖ ∧ ‖x‖≤Real.exp 1) ∨
       ∃x∈L\S,Real.exp (-1)≤‖x‖ ∧ ‖x‖≤Real.exp 1 ∧
         (∀y∈A.leaf x,¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L y ∧
           ∀n:E3,∀c:ℝ,IsFlatBlowdownPlane A n c → inner ℝ y n≠c) ∧
         (S⊆{0} → ¬∃u:E3,‖u‖=1 ∧ ∃c:ℝ,∀y∈A.leaf x,inner ℝ y u=c)):=by
  classical
  obtain ⟨a,ap,sh,all⟩:=some_original_scale_sequence_forces_a_nonzero_singularity_or_a_uniformly_different_regular_normal_for_every_axis s normal
  obtain ⟨f,S,L,l,inc,_,_,at0,sub,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  have shrink:=sh.comp inc.tendsto_atTop
  obtain ⟨m,central,_,par,_,doubles⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s finer shrink A blow reg hits outside
  refine ⟨a ∘ f,l,S,L,A,shrink,finer,at0,sub,blow,reg,hits,outside,m,central,?_⟩
  obtain ⟨x,_,lo,hi,alt⟩:=all f inc finer A reg hits outside m central.1
  rcases alt with sx|⟨hx,angle⟩
  · exact Or.inl ⟨x,sx,lo,hi⟩
  have avoid(y:E3)(hy:y∈A.leaf x)(n:E3)(c:ℝ)(pl:IsFlatBlowdownPlane A n c):inner ℝ y n≠c:=by
    intro hlev
    have yr:=A.leaf_subset_regular hx hy
    have xy:x∈A.leaf y:=Relation.EqvGen.symm x y hy
    have dirs:=A.given_normal_eq_chart_sign hx pl.1 (pl.2.2.2 y yr hlev x xy)
    let b:=euclideanUnitChartNormal (A.patches x hx).position 0
    change n=b ∨ n= -b at dirs
    change 1/8≤dist b m ∧ 1/8≤dist b (-m) at angle
    have sep:b≠m ∧ b≠ -m:=⟨fun e=>by have h:=angle.1;rw [e,dist_self] at h;norm_num at h,
      fun e=>by have h:=angle.2;rw [e,dist_self] at h;norm_num at h⟩
    rcases par n c pl with e|e <;> rcases dirs with d|d
    · exact sep.1 (d.symm.trans e)
    · exact sep.2 (by rw [←e,d,neg_neg])
    · exact sep.2 (d.symm.trans e)
    · exact sep.1 (neg_inj.mp (d.symm.trans e))
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  refine Or.inr ⟨x,hx,lo,hi,fun y hy=>⟨fun dy=>avoid y hy m _ (doubles _ nc nu orth y dy) rfl,avoid y hy⟩,?_⟩
  rintro iso ⟨u,un,c,planar⟩
  have count:(S∩{y:E3|inner ℝ y u=c}).Countable:=(Set.countable_singleton (0:E3)).mono (fun _ hw=>iso hw.1)
  have plane:=an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s finer A blow reg hits outside hx un planar count
  exact avoid x (A.mem_leaf_self x) u c plane (planar x (A.mem_leaf_self x))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_surface_has_an_actual_blowdown_with_a_nonzero_singularity_or_an_entirely_single_leaf_avoiding_every_genuine_flat_plane
