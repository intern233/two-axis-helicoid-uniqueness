import TwoAxisHelicoid.PaperActualRetainedDoublePlaque
import TwoAxisHelicoid.PaperProjectionMatchedPlaque
import TwoAxisHelicoid.PaperUniformSeedNeighborhood

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace


/-- Uniform quantitative local continuation for every original sheet whose seed lies close to a compact part of a regular limit chart. The supplied graph is centered at the original seed itself. -/
theorem BlowdownRegularAtlas.uniform_original_sheet_near_compact_chart
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y : E3} (hy : y ∈ L \ S) (P : ActualRegularLimitPatch s a l L y)
    :
    ∃ r B t:ℝ,0<r ∧ r≤1/4096 ∧ 0<B ∧ 0<t ∧
      ∀ C K:Set ℂ,IsCompact C → C⊆ball 0 r → IsCompact K → K⊆ball 0 r → ∀ ε>0,
      ∃ δ:ℝ,0<δ ∧ ∀ᶠ n in (l:Filter ℕ),∀ z∈C,∀ p:s.carrier,
        dist (a n • coordinateToEuclidean (s.position p)) (coordinateToEuclidean (P.position z))<δ →
        ∃ G:UniformTangentGraph (fun q=>a n • s.position q) N p B t,
        ∃ f:ℂ→s.carrier,ContinuousOn f K ∧ ∀ w∈K,
          f w∈G.parameter '' ball 0 (t/8) ∧ dist (a n • coordinateToEuclidean (s.position (f w))) (coordinateToEuclidean (P.position w))<ε := by
  classical
  obtain ⟨r,B,t,rp,rs,bp,tp,window⟩:=prescribed_single_sheet_retained_over_compact_plaque hN_cont hN_unit hN_perp A hfiner regular hits outside hy P
  refine ⟨r,B,t,rp,rs,bp,tp,?_⟩
  intro C K cC subC cK subK ε ep
  let Y:=fun (n:ℕ) (p:s.carrier)=>a n • coordinateToEuclidean (s.position p)
  let X:=coordinateToEuclidean ∘ P.position
  have cX:ContinuousOn X (ball 0 r):=fun z hz=>(coordinateToEuclidean.continuous.continuousAt.comp (P.analytic z (ball_subset_ball rs hz)).continuousAt).continuousWithinAt
  let property:=fun (n:ℕ) (p:s.carrier)=>∃ G:UniformTangentGraph (fun q=>a n • s.position q) N p B t,
        ∃ f:ℂ→s.carrier,ContinuousOn f K ∧ ∀ w∈K,
          f w∈G.parameter '' ball 0 (t/8) ∧ dist (Y n (f w)) (X w)<ε
  have inhabited:Nonempty s.carrier:=by
    obtain ⟨_,q,_⟩:=(hits y hy.1 univ univ_mem).exists
    exact ⟨q⟩
  let : Nonempty s.carrier:=inhabited
  let small:=min (t/16) (ε/4)
  have sp:0<small:=lt_min (by positivity) (by positivity)
  have st:small≤t/16:=min_le_left _ _
  have se:3*small<ε:=by linarith [min_le_right (t/16) (ε/4)]
  have seq (x:E3) (hx:x∈X '' C) (p:ℕ→s.carrier) (lim:Tendsto (fun n=>Y n (p n)) (l:Filter ℕ) (𝓝 x)) :
      ∀ᶠ n in (l:Filter ℕ),property n (p n):=by
    obtain ⟨z,hz,rfl⟩:=hx
    obtain ⟨D,graphs,near⟩:=window z (subC hz) p lim
    filter_upwards [graphs,near K cK subK small sp] with n gr hitsK
    obtain ⟨G,eqD⟩:=gr
    have eq (q:s.carrier):coordinateToEuclidean (a n • s.position q)=Y n q:=map_smul _ _ _
    obtain ⟨f,cf,matched⟩:=compact_plaque_has_continuous_match G tp X (cX.mono subK) st (by
      intro w hw
      obtain ⟨q,hq,dq⟩:=hitsK w hw
      exact ⟨q,eqD ▸ hq,by rw [eq];exact dq⟩)
    refine ⟨G,f,cf,?_⟩
    intro w hw
    obtain ⟨mem,dist'⟩:=matched w hw
    rw [eq] at dist'
    exact ⟨mem,dist'.trans se⟩
  obtain ⟨δ,dp,near⟩:=uniform_neighborhood_of_converging_seeds l hfiner Y property (cC.image_of_continuousOn (cX.mono subC)) seq
  exact ⟨δ,dp,near.mono (fun n h z hz p d=>h (X z) ⟨z,hz,rfl⟩ p d)⟩

end TwoAxisHelicoid.Paper
