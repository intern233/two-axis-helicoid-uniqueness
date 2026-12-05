import TwoAxisHelicoid.PaperRadialGrowthRecordsGiveOneMarkedSphereAndVanishingMarksAtTheOrigin
import TwoAxisHelicoid.PaperNoRadialGrowthRecordCanSurviveAnyTrueAxialBlowdown
import TwoAxisHelicoid.PaperUnconditionalOriginalTwoAxisEquatorialEstimates
import TwoAxisHelicoid.PaperAnActualMaterialAxialConjugateHasABoundedOnCompactSetsGlobalCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A locally bounded cutoff of the genuine axial conjugate has at most
linear ambient growth. This applies to the actual common true-axis frame
of the original nonfillable candidate on all its shrinking sequences. -/
theorem no_fill_true_axial_conjugate_with_locally_bounded_core_has_global_linear_growth
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (F:s.carrier→ℝ)(bounded:∀C:ℝ,∃B:ℝ,∀p,‖coordinateToEuclidean (s.position p)‖≤C → |F p|≤B)
    {D:ℝ}(eq:∀p,D≤‖coordinateToEuclidean (s.position p)‖ → F p=inner ℝ m (coordinateToEuclidean (Y p))):
    ∃C:ℝ,∀p,|F p|≤C*(1+‖coordinateToEuclidean (s.position p)‖):=by
  by_contra missing
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨q,a,b,pos,shrink,fast,norm,mark,innerBound⟩:=
    superlinear_original_growth_produces_a_unit_record_and_a_linear_inner_mark_bound X F bounded missing
  let v:=fun i=>a i • X (q i)
  obtain ⟨x,_,φ,inc,conv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,v i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (norm i))
  obtain ⟨ψ,S,P,l,more,_,_,origin,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=
    paper_raw_blowdown_regular_atlas s (a ∘ φ) (fun i=>pos _) (shrink.comp inc.tendsto_atTop)
  let θ:=φ ∘ ψ
  have sh:Tendsto (a ∘ θ) atTop (𝓝 0):=shrink.comp (inc.comp more).tendsto_atTop
  have ft:=common (a ∘ θ) sh finer A origin blow reg hits outside
  have clean:=two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hT no
    horizontal vertical finer sh A blow reg hits outside ft
  have capture:=raw_central_plane_regularity_confines_all_singularities_to_true_axis s horizontal vertical finer sh A
    blow reg hits outside A.closedL m axis ft clean
  have planes:=every_raw_leaf_of_nonfillable_surface_contains_full_plane_in_closure s (a ∘ θ) sh finer A
    blow reg hits outside hs normal hT no
  have nrm:IsGeometricUnitNormalField s.image N:=hs.symm ▸ normal
  have mcv:Tendsto (fun i=>b (θ i)*(a (θ i)*F (q (θ i)))) (l:Filter ℕ) (𝓝 1):=
    tendsto_const_nhds.congr (fun i=>(mark (θ i)).symm)
  exact no_superlinear_conjugate_record_survives_any_common_true_axis_blowdown s ck Y R law nrm horizontal vertical
    finer sh A blow reg hits outside axis ft capture origin planes F eq ((fast.comp (inc.comp more).tendsto_atTop).mono_left finer)
    (fun i p=>innerBound (θ i) p) (q ∘ θ) ((conv.comp more.tendsto_atTop).mono_left finer) mcv

/-- For any original end primitive, including any choice of its additive
constant, the genuine axial component grows at most linearly outside one
fixed physical ball. No bound is required of its arbitrary core values. -/
theorem no_fill_true_axial_companion_always_has_linear_growth_outside_a_fixed_ball
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    :∃C:ℝ,∃D>0,∀p,D≤‖coordinateToEuclidean (s.position p)‖ →
      |inner ℝ m (coordinateToEuclidean (Y p))|≤C*(1+‖coordinateToEuclidean (s.position p)‖):=by
  obtain ⟨F,cap,D,dp,eq⟩:=the_true_axial_companion_admits_a_global_cutoff_bounded_on_each_ambient_ball
    s ck Y (fun p u off hd=>(law p u off hd).1) m
  obtain ⟨C,bound⟩:=no_fill_true_axial_conjugate_with_locally_bounded_core_has_global_linear_growth
    s hs normal hT no horizontal vertical axis common ck Y R law F cap eq
  refine ⟨C,D,dp,fun p large=>?_⟩
  rw [←eq p large]
  exact bound p
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_true_axial_conjugate_with_locally_bounded_core_has_global_linear_growth
#print axioms TwoAxisHelicoid.Paper.no_fill_true_axial_companion_always_has_linear_growth_outside_a_fixed_ball

