import TwoAxisHelicoid.PaperRawOriginConeConjugateBlowup
import TwoAxisHelicoid.PaperConicalHeightFluxMaximizers
import TwoAxisHelicoid.PaperSmoothConicalContactNormal
import TwoAxisHelicoid.PaperHarmonicLeafDiskFullTangent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- True high-conjugate-flux marks in shrinking spatial caps can
simultaneously maximize conical height up to flux expenditure and
have their full physical tangent plane arbitrarily close to the
prescribed conical height normal. -/
theorem raw_isolated_axis_polar_marks_with_conical_contact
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
    ∃η:ℝ,0<η ∧ ∀κ:ℝ,0 < κ → κ < η → ∀ r:ℝ,0 < r → r ≤ 1 → ∀ M slope:ℝ,0 < slope →
      let g:=fun y:E3=>inner ℝ y m-κ*‖y‖
      ∃y∈A.leaf m,0<‖y‖ ∧ ‖y‖<r ∧ 0<g y ∧ M < |φ y| ∧
        (∀z∈A.leaf m,‖z‖≤1 → g y<g z → slope*(g z-g y) < |φ y|-|φ z|) ∧
        ∀u∈A.tangentPlane y,|inner ℝ (coordinateToEuclidean u) (m-(κ/‖y‖) • y)|≤
          (4/slope)*‖coordinateToEuclidean u‖:=by
  obtain ⟨η,ep,cap⟩:=raw_isolated_axis_conjugate_blowup_in_positive_cone
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  obtain ⟨reg,_,side,_,_,_,_,closedSide,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  refine ⟨η,ep,?_⟩
  intro κ kp ke r rp r1 M slope lp
  obtain ⟨y,yw,yp,yr,_,hy,big,maximal⟩:=conical_height_maximizers_of_unbounded_polar_flux m φ flat.1
    (fun y yw=>(side y yw).1) closedSide ct cap kp ke lp rp M
  refine ⟨y,yw,yp,yr,hy,big,maximal,?_⟩
  have disk:y∈range (fun w:complexUnitDisk=>Z (w:ℂ)):=ran ▸ yw
  obtain ⟨w,rfl⟩:=disk
  have leaf(t:ℂ)(ht:t∈complexUnitDisk):Z t∈A.leaf m:=ran ▸ mem_range_self (⟨t,ht⟩:complexUnitDisk)
  have near:=conformal_disk_conical_contact_normal Z F φ m b flat.1 geo an rep w.property yp (yr.trans_le r1) lp
    (fun t ht=>maximal (Z t) (leaf t ht))
  intro u hu
  obtain ⟨v,jet⟩:=harmonic_leaf_disk_realizes_tangent_vectors finer A regular reg Z leaf
    (fun t ht=>⟨(geo t ht).1,(geo t ht).2.2⟩) w.property u hu
  simpa only [jet] using near v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axis_polar_marks_with_conical_contact
