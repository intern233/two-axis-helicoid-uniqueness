import TwoAxisHelicoid.PaperIsolatedConjugateUnbounded
import TwoAxisHelicoid.PaperIsolatedInwardFluxStep
import TwoAxisHelicoid.PaperOriginConeConjugateComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Every physical conjugate height on the isolated positive leaf
is unbounded in a fixed positive angular cap arbitrarily close
to the spatial origin. -/
theorem raw_isolated_axis_conjugate_blowup_in_positive_cone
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

    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(b:ℝ)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)

    (ct:ContinuousOn φ (A.leaf m)):
    ∃η:ℝ,0<η ∧ ∀r:ℝ,0<r → ∀M:ℝ,∃y∈A.leaf m,
      ‖y‖≤r ∧ η*‖y‖ ≤ inner ℝ y m ∧ M < |φ y|:=by
  obtain ⟨_,_,side,_,_,_,_,closedSide,_⟩:=
    isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
      s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨P,np,split,ker⟩:=complex_projection_normal_plane_estimates m flat.1
  obtain ⟨θ,tp,step⟩:=raw_equatorial_inward_logarithmic_flux_step
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
      Z F φ b emb ran geo an rep P np split ker
  obtain ⟨η,ep,promote⟩:=compare_conjugate_on_balls_to_origin_cone m P φ np split flat.1
    (fun y hy=>(side y hy).1) closedSide ct tp step
  refine ⟨η,ep,?_⟩
  intro r rp M
  by_contra! small
  exact raw_isolated_axis_conjugate_unbounded_on_spatial_balls
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
    ⟨Z,F,φ,b,emb,ran,geo,an,rep,promote r rp M small⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axis_conjugate_blowup_in_positive_cone
