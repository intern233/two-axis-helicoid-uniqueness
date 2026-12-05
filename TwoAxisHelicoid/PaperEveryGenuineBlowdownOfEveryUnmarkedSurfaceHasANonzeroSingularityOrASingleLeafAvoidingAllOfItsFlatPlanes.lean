import TwoAxisHelicoid.PaperTheNormalLinesOfAnUnmarkedOriginalSurfaceCannotFlattenOnAllPuncturedCompactsAlongAnyShrinkingScaleFilter
import TwoAxisHelicoid.PaperEveryArbitraryOriginalSurfaceHasAnActualBlowdownWithANonzeroSingularityOrASingleLeafAvoidingEveryFullFlatPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- For every given true blowdown, either there is a singular point away from zero
or an entire single nonplanar regular leaf misses all genuine affine planes of this
same atlas. Neither the scale sequence nor the atlas is chosen to realize the alternatives. -/
theorem every_actual_blowdown_of_every_original_unmarked_surface_has_a_nonzero_singularity_or_an_entire_single_nonplanar_leaf_avoiding_every_flat_plane
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)

    : (∃z∈S,z≠0) ∨ ∃x∈L\S,
        (∀y∈A.leaf x,(∀(N:E3→E3),IsGeometricUnitNormalField s.image N→
          ¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L y) ∧
          ∀u:E3,∀c:ℝ,IsFlatBlowdownPlane A u c→inner ℝ y u≠c) ∧
        ¬∃u:E3,‖u‖=1 ∧ ∃c:ℝ,∀y∈A.leaf x,inner ℝ y u=c:=by
  classical
  by_cases nonzero:∃z∈S,z≠0
  · exact Or.inl nonzero
  right
  have iso:S⊆{0}:=by intro z hz;by_contra h;exact nonzero ⟨z,hz,h⟩
  obtain ⟨m,central,_,par,_,doubles⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s finer shrinks A blowup regular hits outside
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  have existsPoint:∃x:E3,∃hx:x∈L\S,let b:=euclideanUnitChartNormal (A.patches x hx).position 0
        b≠m ∧ b≠ -m:=by
    by_contra! all
    apply no_shrinking_filter_of_any_original_surface_has_parallel_material_normal_lines_on_all_punctured_compacts
      (l:Filter ℕ) s normal a A.positive (shrinks.mono_left finer) central.1
    intro K ck zero η ep
    apply uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques s normal finer A regular hits outside ck _ ep
    intro z zk zl
    have hz:z∈L\S:=⟨zl,fun hs=>zero ((show z=0 from iso hs) ▸ zk)⟩
    refine ⟨hz,?_⟩
    let b:=euclideanUnitChartNormal (A.patches z hz).position 0
    by_cases eq:b=m
    · exact Or.inl eq.symm
    · have neg:b= -m:=by by_contra missing;exact all z hz ⟨eq,missing⟩
      exact Or.inr (by rw [show euclideanUnitChartNormal (A.patches z hz).position 0=b from rfl,neg,neg_neg])
  obtain ⟨x,hx,angle⟩:=existsPoint
  have avoid(y:E3)(hy:y∈A.leaf x)(n:E3)(c:ℝ)(pl:IsFlatBlowdownPlane A n c):inner ℝ y n≠c:=by
    intro hlev
    have yr:=A.leaf_subset_regular hx hy
    have xy:x∈A.leaf y:=Relation.EqvGen.symm x y hy
    have dirs:=A.given_normal_eq_chart_sign hx pl.1 (pl.2.2.2 y yr hlev x xy)
    let b:=euclideanUnitChartNormal (A.patches x hx).position 0
    change n=b ∨ n= -b at dirs
    have sep:b≠m ∧ b≠ -m:=angle
    rcases par n c pl with e|e <;> rcases dirs with d|d
    · exact sep.1 (d.symm.trans e)
    · exact sep.2 (by rw [←e,d,neg_neg])
    · exact sep.2 (d.symm.trans e)
    · exact sep.1 (neg_inj.mp (d.symm.trans e))
  refine ⟨x,hx,fun y hy=>⟨?_,avoid y hy⟩,?_⟩
  · intro N hN dy
    obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl hN
    exact avoid y hy m _ (doubles _ nc nu orth y dy) rfl
  rintro ⟨u,un,c,planar⟩
  have count:(S∩{y:E3|inner ℝ y u=c}).Countable:=(Set.countable_singleton (0:E3)).mono (fun _ hw=>iso hw.1)
  have plane:=an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s finer A blowup regular hits outside hx un planar count
  exact avoid x (A.mem_leaf_self x) u c plane (planar x (A.mem_leaf_self x))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_blowdown_of_every_original_unmarked_surface_has_a_nonzero_singularity_or_an_entire_single_nonplanar_leaf_avoiding_every_flat_plane
