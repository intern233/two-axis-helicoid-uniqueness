import TwoAxisHelicoid.PaperHeightConjugateBoundedOnBalls
import TwoAxisHelicoid.PaperConjugateBoundedJetObstruction
import TwoAxisHelicoid.PaperIsolatedLogHeightHessian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

/-- At an isolated origin a physical positive-axis leaf cannot have a height conjugate bounded on spatial balls. -/
theorem raw_isolated_axis_conjugate_unbounded_on_spatial_balls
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
    : ¬HasHeightConjugateBoundedOnBalls (A.leaf m) m := by
  intro bounded
  obtain ⟨P,α,X,Y,np,split,_,_,ap,_,cy,leaf,sm,obstruct⟩:=
    single_sheet_jet_obstruction_of_bounded_conjugate s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat bounded
  obtain ⟨K,kp,T,estimate⟩:=
    raw_equatorial_log_height_hessian_bound s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat P np split Y cy leaf (logAngularHorn α X) (isOpen_logAngularHorn ap X)
      (fun z hz=>(sm z hz).1) (fun z hz=>(sm z hz).2.2.1)
  apply obstruct K kp.le
  filter_upwards [eventually_gt_atTop T] with x hx z hz hzx i j
  simpa only [hzx] using estimate z hz (hzx.symm ▸ hx) i j
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axis_conjugate_unbounded_on_spatial_balls
