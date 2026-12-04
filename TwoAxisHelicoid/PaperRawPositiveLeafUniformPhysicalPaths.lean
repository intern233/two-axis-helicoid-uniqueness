import TwoAxisHelicoid.PaperActualSingleSheetUniformPhysicalPaths
import TwoAxisHelicoid.PaperUniformPositivePhysicalJoins
import TwoAxisHelicoid.PaperIsolatedRawNormalAxisLeaf

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- For any specified two points of the actual positive leaf, all
original points close to their respective endpoints admit uniform
physical Lipschitz paths with a common strictly positive height floor. -/
theorem raw_original_axis_positive_leaf_uniform_original_paths
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    : ∀x∈A.leaf m,∀y∈A.leaf m,
      UniformPositivePhysicalJoin (fun j (q:s.carrier)=>a j • coordinateToEuclidean (s.position q))
        (l:Filter ℕ) (fun z=>inner ℝ z m) x y:=by
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  apply connected_uniform_positive_physical_joins _ _ _ (A.leaf m) (A.leaf_isConnected m).isPreconnected
  · intro x hx r rp
    exact finer (hits x (A.leaf_subset_regular reg hx).1 (ball x r) (ball_mem_nhds _ rp))
  intro x hx
  have pos:0 < inner ℝ x m:=(side x hx).1
  let H(z:E3):=inner ℝ z m
  have hc:Continuous H:=continuous_id.inner continuous_const
  obtain ⟨ε,ep,small⟩:=Metric.continuousAt_iff.mp (hc.continuousAt (x:=x)) (H x/2) (half_pos pos)
  obtain ⟨η,K,ηp,_,near⟩:=actual_single_sheet_original_uniform_lipschitz_paths finer A (A.leaf_subset_regular reg hx)
    (regular x (A.leaf_subset_regular reg hx).2) hits outside N nc unit orth (side x hx).2 ε ep
  refine ⟨η,H x/2,K,ηp,half_pos pos,?_⟩
  filter_upwards [near] with j paths p q hp hq
  obtain ⟨γ,lg,start,finish,region⟩:=paths p q hp hq
  refine ⟨γ,lg,start,finish,?_⟩
  intro t
  have close:=small (mem_ball.mp (region t).2)
  rw [Real.dist_eq] at close
  exact ⟨(region t).1,by change H x/2≤H (γ t);linarith [(abs_lt.mp close).1]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_positive_leaf_uniform_original_paths
