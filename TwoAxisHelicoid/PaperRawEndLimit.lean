import TwoAxisHelicoid.PaperRawBlowdownSingularDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
/-- A blowdown of the original unmarked surface with its actual convergence, curvature concentration and support. -/
structure RawEndLimit (s:PaperSurface)(a:ℕ→ℝ) where
  shrinks:Tendsto a atTop (𝓝 0)
  P:Set E3
  L:Set E3
  l:Ultrafilter ℕ
  atlas:BlowdownRegularAtlas s a l P L
  finer:(l:Filter ℕ)≤atTop
  origin:(0:E3)∈P
  pClosed:IsClosed P
  lClosed:IsClosed L
  inside:P⊆L
  dimension:dimH P≤1
  singular:∀x∈P,∀U∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U ∧
    C<surfaceCurvatureScale (fun w=>a i • s.position w) q
  regular:∀x∉P,∃U∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U→
    surfaceCurvatureScale (fun w=>a i • s.position w) q≤C
  hits:∀x∈L,∀U∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U
  outside:∀x∉L,∃U∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉U

/-- Every positive vanishing sequence of physical scales admits such a limit on a subsequence. -/
theorem exists_raw_end_limit_on_subsequence (s:PaperSurface)(a:ℕ→ℝ)(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)):
    ∃φ:ℕ→ℕ,StrictMono φ ∧ Nonempty (RawEndLimit s (a ∘ φ)):=by
  obtain ⟨φ,S,L,l,inc,sc,lc,orig,sub,fine,sing,reg,hits,out,⟨A⟩,dim⟩:=paper_raw_blowdown_singular_dimension s a ap sh
  exact ⟨φ,inc,⟨⟨sh.comp inc.tendsto_atTop,S,L,l,A,fine,orig,sc,lc,sub,dim,sing,reg,hits,out⟩⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_raw_end_limit_on_subsequence
