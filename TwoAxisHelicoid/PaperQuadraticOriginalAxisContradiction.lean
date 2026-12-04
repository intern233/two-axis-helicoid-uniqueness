import TwoAxisHelicoid.PaperRawSingleSheetSecondJetObstruction
import TwoAxisHelicoid.PaperRawOriginalAxisLogHeightHessian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

/-- The isolated origin with a flat plane normal to an original axis is
impossible in the quadratic-decay branch. The true logarithmic graph
admits incompatible upper and lower estimates from two independent
differential arguments. -/
theorem raw_quadratic_isolated_original_axis_impossible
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
    {C R₀:ℝ}(cp:0<C)(quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    : False := by
  obtain ⟨P,α,X,Y,np,split,_,_,ap,_,cy,leaf,sm,obstruct⟩:=
    raw_original_axis_single_sheet_obstructs_log_hessian_bound s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
  obtain ⟨K,kp,T,estimate⟩:=
    raw_original_axis_log_height_hessian_bound s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split Y cy leaf (logAngularHorn α X) (isOpen_logAngularHorn ap X)
      (fun z hz=>(sm z hz).1) (fun z hz=>(sm z hz).2.2.1)
  apply obstruct K kp.le
  filter_upwards [eventually_gt_atTop T] with x hx z hz hzx i j
  simpa only [hzx] using estimate z hz (hzx.symm ▸ hx) i j
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_quadratic_isolated_original_axis_impossible
