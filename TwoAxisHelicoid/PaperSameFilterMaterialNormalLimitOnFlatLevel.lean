import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- If a material sequence approaches a regular point on an actual flat
level and its original normals tend to a vector, that vector is one of
the two actual normals to the level. Both limits use the same filter. -/
theorem same_filter_material_normal_limit_on_flat_level
    {s:PaperSurface}{N:s.carrier→E3}(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)(finer:(l:Filter ℕ)≤atTop)
    (reg:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) q≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {x m b:E3}{c:ℝ}(xr:x∈L \ S)(flat:IsFlatBlowdownPlane A m c)(level:inner ℝ x m=c)
    {p:ℕ→s.carrier}(conv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x))
    (nb:Tendsto (fun i=>N (p i)) (l:Filter ℕ) (𝓝 b)):b=m ∨ b= -m:=by
  obtain ⟨σ,sg,lim⟩:=regular_seq_unit_normal_tendsto unit orth A finer reg hits outside xr conv
  have ms:=A.given_normal_eq_chart_sign xr flat.1 (flat.2.2.2 x xr level x (A.mem_leaf_self x))
  have hs:=tendsto_nhds_unique nb lim
  rcases sg with rfl|rfl <;> rcases ms with h|h <;> simp [hs,h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.same_filter_material_normal_limit_on_flat_level
