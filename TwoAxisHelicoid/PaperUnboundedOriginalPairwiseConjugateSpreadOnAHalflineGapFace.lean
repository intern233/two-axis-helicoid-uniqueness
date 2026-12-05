import TwoAxisHelicoid.PaperOriginalAxialConjugatesCoverEveryWindowAtAnUnboundedGapFace
import TwoAxisHelicoid.PaperEveryMissingHeightBetweenSingularObstructionsIsInABoundedGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- On the boundary plane of an unbounded axial gap, pairs of original samples
have unbounded limiting axial conjugate differences. Both position limits
are regular, and there is no moving reference or additive normalization. -/
theorem raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t c τ:ℝ}(gap:t • m∉S)(sgn:τ=1 ∨ τ= -1)
    (halfline:connectedComponentIn {q:ℝ|q • m∉S} t={q:ℝ|0<τ*(q-c)})
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) 
    (T:ℝ):
    ∃u:ℝ,T<u ∧ ∃qPlus qMinus:E3,qPlus≠c • m ∧ qMinus≠c • m ∧ inner ℝ qPlus m=c ∧ inner ℝ qMinus m=c ∧ qPlus∉S ∧ qMinus∉S ∧
    ∃pPlus pMinus:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (pPlus j))) (l:Filter ℕ) (𝓝 qPlus) ∧
      Tendsto (fun j=>a j • coordinateToEuclidean (s.position (pMinus j))) (l:Filter ℕ) (𝓝 qMinus) ∧
      Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (pPlus j))-a j • coordinateToEuclidean (Y (pMinus j))) m)
        (l:Filter ℕ) (𝓝 u):=by
  have windows:=raw_halfline_gap_forces_dense_original_axial_companion_samples_on_its_finite_face s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf gap sgn halfline K Y R ck rc ru ro companion
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have xr:=(raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap).1.1
  obtain ⟨b,bb⟩:=local_set_hits_have_full_converging_selection _ (hits (t • m) xr)
  obtain ⟨u,ue,qPlus,ua,ul,us,useq⟩:=windows (T+2) 1 (by norm_num)
  obtain ⟨v,ve,qMinus,va,vl,vs,vseq⟩:=windows 0 1 (by norm_num)
  obtain ⟨pPlus,cxPlus,cyPlus⟩:=useq b (bb.mono_left finer)
  obtain ⟨pMinus,cxMinus,cyMinus⟩:=vseq b (bb.mono_left finer)
  refine ⟨u-v,by linarith [(abs_lt.mp ue).1,(abs_lt.mp ve).2],qPlus,qMinus,ua,va,ul,vl,us,vs,pPlus,pMinus,cxPlus,cxMinus,?_⟩
  simpa only [inner_sub_left,sub_sub_sub_cancel_right] using cyPlus.sub cyMinus
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face
