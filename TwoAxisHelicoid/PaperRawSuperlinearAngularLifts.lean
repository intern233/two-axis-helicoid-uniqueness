import TwoAxisHelicoid.PaperRawLowPhysicalProjection
import TwoAxisHelicoid.PaperSuperlinearAngularLifts
import TwoAxisHelicoid.PaperRawDyadicLogHeightOscillation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- Genuine superlinear two-sided angular continuation at each far
low point of the isolated-axis leaf. -/
theorem raw_original_axis_superlinear_angular_lifts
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

    (P:E3→L[ℝ]ℂ)(np:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    ∃α X:ℝ,0 < α ∧ 1≤X ∧ ∀x:ℝ,X≤x → ∀y:↥(A.leaf m),
      inner ℝ (y:E3) m≤Real.exp (x/4) → Real.exp x≤‖P y‖ →
      ∃G:C(Icc (-1:ℝ) 1,↥(A.leaf m)),G ⟨0,by constructor <;> norm_num⟩=y ∧
        ∀t,P (G t)=Complex.exp ((x*x^α*(t:ℝ)) • I)*P y ∧ inner ℝ ((G t):E3) m≤Real.exp (x/2):=by
  obtain ⟨δ,dp,loc⟩:=raw_original_axis_low_physical_projection_local_homeomorph
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split
  obtain ⟨q,D,η,qp,qs,ep,et,j₀,spec⟩:=raw_original_axis_dyadic_log_height_oscillation
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad P np split ker
  obtain ⟨_,_,side,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let p(y:↥(A.leaf m)):=P (y:E3)
  let h(y:↥(A.leaf m)):=inner ℝ (y:E3) m
  apply superlinear_angular_lifts_of_dyadic_oscillation p h (P.continuous.comp continuous_subtype_val)
    (continuous_subtype_val.inner continuous_const) (fun v=>(side _ v.2).1) dp qp qs ep et j₀ loc
  intro j hj n v lo
  obtain ⟨F,F0,gr⟩:=spec j hj v v.2 lo
  let G:C(closedBall (0:ℂ) 1,↥(A.leaf m)):=⟨fun z=>⟨F z,(gr z).1⟩,F.continuous.subtype_mk _⟩
  exact ⟨G,Subtype.ext F0,fun z=>⟨(gr z).2.1,(gr z).2.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_superlinear_angular_lifts
