import TwoAxisHelicoid.PaperRegularLimitPatchAlong
import TwoAxisHelicoid.LocalSetLimitFullSelections
import TwoAxisHelicoid.EmbeddedMinimalLimitCompatibility
import TwoAxisHelicoid.PaperBlowdownRegularSheets

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A genuine regular minimal patch obtained as a local C1 limit of
actual dilations. This is output data, constructed below from raw
paper surfaces and regular-set curvature bounds. -/
structure ActualRegularLimitPatch (s:PaperSurface) (a:ℕ → ℝ)
    (l:Ultrafilter ℕ) (L:Set E3) (x:E3) where
  parameter : ℕ → ℂ → s.carrier
  position : ℂ → Fin 3 → ℝ
  center : coordinateToEuclidean (position 0)=x
  analytic : AnalyticOnNhd ℝ position (ball 0 (1/4096))
  harmonic : HarmonicOnNhd position (ball 0 (1/4096))
  conformal : ∀ z∈ball 0 (1/4096),ConformalCoordinateDerivatives position z
  regular : ∀ z∈ball 0 (1/4096),Injective (fderiv ℝ position z)
  in_limit : ∀ z∈ball 0 (1/4096),coordinateToEuclidean (position z)∈L
  differentiable : ∀ n z,z∈ball 0 (1/4096) →
    DifferentiableAt ℝ (fun z => a n•s.position (parameter n z)) z
  values : TendstoLocallyUniformlyOn (fun n z => a n•s.position (parameter n z)) position
    (l:Filter ℕ) (ball 0 (1/4096))
  derivatives : TendstoLocallyUniformlyOn
    (fun n => fderiv ℝ (fun z => a n•s.position (parameter n z))) (fderiv ℝ position)
    (l:Filter ℕ) (ball 0 (1/4096))

/-- Construct regular patches on all original indices using one
prescribed ultrafilter, from the actual spatial-limit hit/miss and
regular curvature properties. -/
theorem paper_regular_spatial_limit_actual_patch (s:PaperSurface)
    (l:Ultrafilter ℕ) (finer:(l:Filter ℕ)≤atTop)
    (a:ℕ → ℝ) (positive:∀ n,0<a n) {S L:Set E3}
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n•coordinateToEuclidean (s.position q)∈V →
        surfaceCurvatureScale (fun w => a n•s.position w) q≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,
      a n•coordinateToEuclidean (s.position q)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,
      a n•coordinateToEuclidean (s.position q)∉V)
    {x:E3} (inside:x∈L\S) : Nonempty (ActualRegularLimitPatch s a l L x) := by
  obtain ⟨p,converges⟩ := local_set_hits_have_full_converging_selection
    (fun n q => a n•coordinateToEuclidean (s.position q)) (hits x inside.1)
  obtain ⟨V,near,B,bound⟩ := regular x inside.2
  obtain ⟨ψ,P,center,analytic,harmonic,jets,diff,values,derivatives⟩ :=
    paper_regular_limit_patch_along s l finer a positive p converges near B bound outside
  exact ⟨⟨ψ,P,center,analytic,harmonic,
    (fun z hz => (jets z hz).1), (fun z hz => (jets z hz).2.1),
    (fun z hz => (jets z hz).2.2),diff,values,derivatives⟩⟩

/-- Any two actual regular minimal limit patches at the same common
sequence filter agree as open surface patches whenever they meet. -/
theorem ActualRegularLimitPatch.compatible {s:PaperSurface} {a:ℕ → ℝ}
    (positive:∀ n,0<a n) {l:Ultrafilter ℕ} {L:Set E3} {x y:E3}
    (P:ActualRegularLimitPatch s a l L x) (Q:ActualRegularLimitPatch s a l L y)
    {z w:ℂ} (zP:z∈ball 0 (1/4096)) (wQ:w∈ball 0 (1/4096))
    (same:P.position z=Q.position w) {U V:Set ℂ} (nearU:U∈𝓝 z) (nearV:V∈𝓝 w) :
    ∃ A B:Set ℂ,IsOpen A ∧ IsOpen B ∧ z∈A ∧ w∈B ∧ A⊆U ∧ B⊆V ∧
      InjOn P.position A ∧ InjOn Q.position B ∧ P.position '' A=Q.position '' B := by
  have embedded (n:ℕ) : IsEmbedding (fun q => a n•s.position q) :=
    (Homeomorph.smulOfNeZero (a n) (positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have regular (n:ℕ) (q:s.carrier) :
      RegularImmersionChart (fun w => a n•s.position w) (chartAt ℂ q) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (positive n) 0
  exact embedded_minimal_c1_limits_compatible (fun n q => a n•s.position q) embedded regular
    P.parameter Q.parameter isOpen_ball isOpen_ball P.analytic Q.analytic P.harmonic Q.harmonic
    P.conformal Q.conformal P.regular Q.regular P.differentiable Q.differentiable
    P.derivatives Q.derivatives P.values Q.values zP wQ same nearU nearV

/-- Raw two-axis blowdowns yield regular minimal patches covering the
regular spatial limit, all at one common ultrafilter. In particular
the preceding theorem supplies genuine mutual patch compatibility.
No foliation by planes or singular-line conclusion is assumed. -/
theorem paper_two_axis_blowdown_compatible_regular_sheets (s:PaperSurface)
    (horizontal:∀ t:ℝ,(![t,0,0]:Fin 3 → ℝ)∈range s.position)
    (vertical:∀ t:ℝ,(![0,0,t]:Fin 3 → ℝ)∈range s.position)
    (a:ℕ → ℝ) (positive:∀ n,0<a n) (shrinks:Tendsto a atTop (𝓝 0)) :
    ∃ (φ:ℕ → ℕ) (S L:Set E3) (l:Ultrafilter ℕ),StrictMono φ ∧ IsClosed S ∧ IsClosed L ∧
      (0:E3)∈S ∧ S⊆L ∧ (l:Filter ℕ)≤atTop ∧
      (∀ x∈S,∀ V∈𝓝 x,∀ B:ℝ,∀ᶠ n in atTop,∃ q:s.carrier,
        a (φ n)•coordinateToEuclidean (s.position q)∈V ∧
          B<surfaceCurvatureScale (fun w => a (φ n)•s.position w) q) ∧
      (∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
        a (φ n)•coordinateToEuclidean (s.position q)∈V →
          surfaceCurvatureScale (fun w => a (φ n)•s.position w) q≤B) ∧
      (∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,
        a (φ n)•coordinateToEuclidean (s.position q)∈V) ∧
      (∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,
        a (φ n)•coordinateToEuclidean (s.position q)∉V) ∧
      (∀ x∈L\S,Nonempty (ActualRegularLimitPatch s (a∘φ) l L x)) ∧
      ∀ δ:ℝ,0<δ → ∀ᶠ n in atTop,∀ c:E3,δ≤‖c‖ → ∀ r:ℝ,r≤δ/2 →
        ∀ p:s.carrier,a (φ n)•coordinateToEuclidean (s.position p)∈ball c r →
          Nonempty (connectedComponentIn
            ((fun q => a (φ n)•coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ complexUnitDisk) := by
  obtain ⟨φ,S,L,mono,closedS,closedL,origin,subset,blowup,regular,hits,outside,_,disks⟩ :=
    paper_two_axis_blowdown_regular_minimal_sheets s horizontal vertical a positive shrinks
  let l:Ultrafilter ℕ := Ultrafilter.of atTop
  have finer:(l:Filter ℕ)≤atTop := Ultrafilter.of_le atTop
  refine ⟨φ,S,L,l,mono,closedS,closedL,origin,subset,finer,blowup,regular,hits,outside,?_,disks⟩
  intro x hx
  exact paper_regular_spatial_limit_actual_patch s l finer (a∘φ) (fun n => positive (φ n))
    regular hits outside hx

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_regular_spatial_limit_actual_patch
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.compatible
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_blowdown_compatible_regular_sheets
