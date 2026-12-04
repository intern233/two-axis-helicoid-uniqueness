import TwoAxisHelicoid.PaperRawSingularCenteredGraphs
import TwoAxisHelicoid.TwoAxisSingularConicalWedge
import TwoAxisHelicoid.TwoAxisGlobalNormalAndThirdAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- Uniform exclusion tubes around the smoothly filled physical leaf
graphs at all nonzero singular points of a raw blowdown. The radius
constant and cone angle are chosen before the singular center. -/
theorem raw_singular_graphs_with_uniform_forbidden_balls
    (s : PaperSurface) (a : ℕ→ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits : ∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    ∃ c α:ℝ,0<c ∧ 0<α ∧ ∀ x∈S,x≠0 →
      ∃ (r:ℝ) (P:RawSingularCenteredGraph A x r),c*‖x‖≤r ∧ r≤‖x‖/32 ∧
        ∀ z∈ball (0:ℂ) r \ {0},Disjoint (ball (coordinateToEuclidean (P.position z)) (α*‖z‖)) S := by
  obtain ⟨N,hc,hn,hp⟩ := paper_surface_exists_continuous_unit_normal s
  obtain ⟨c,α,_,cp,ap,_,all⟩ := paper_uniform_singular_conical_wedges paper_unconditional_one_sided_disk_estimate s
    hc hn hp a shrinks finer A blowup regular hits outside
  refine ⟨c,α,cp,ap,?_⟩
  intro x hx nz
  obtain ⟨r,T,u,y,rp,lo,hi,orth,u0,sm,small,yr,into,_,wedge⟩ := all hx nz
  have slope z (hz:z∈ball (0:ℂ) r) : ‖fderiv ℝ u z‖≤1/100 := by
    by_cases ne:z=0
    · subst z
      apply le_of_tendsto (((sm 0 hz).1.continuousAt_fderiv (by simp)).norm.tendsto.mono_left
        (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
      filter_upwards [self_mem_nhdsWithin,
        (nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) rp) : ball (0:ℂ) r∈𝓝[≠] (0:ℂ))] with y hy yr'
      exact (small y ⟨yr',hy⟩).2
    · exact (small z ⟨hz,ne⟩).2
  let P:RawSingularCenteredGraph A x r := ⟨T.symm,fun v w=>by simpa using (orth (T.symm v) (T.symm w)).symm,
    u,u0,sm,slope,y,yr,into⟩
  refine ⟨r,P,lo,hi,?_⟩
  intro z hz
  apply Set.disjoint_left.mpr
  intro v hv
  apply (wedge z hz).1 v
  have eq : coordinateToEuclidean (P.position z)=x+coordinateToEuclidean (T.symm ![z.re,z.im,u z]) := by
    change coordinateToEuclidean (T.symm (euclideanGraph u z)+ WithLp.ofLp x)=_
    rw [map_add,add_comm]
    rfl
  rwa [eq] at hv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_graphs_with_uniform_forbidden_balls
