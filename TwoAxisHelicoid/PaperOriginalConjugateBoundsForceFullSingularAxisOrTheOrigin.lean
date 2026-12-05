import TwoAxisHelicoid.PaperAnyBoundOnNonzeroPlaneCompanionSpreadForcesSingularAxisConnectedness
import TwoAxisHelicoid.PaperAnyNontrivialProperClosedSymmetricSingularIntervalHasAPositiveHalflineFace
import TwoAxisHelicoid.PaperUnboundedOriginalPairwiseConjugateSpreadOnAHalflineGapFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On every true raw atlas the original axial companion bound on nonzero
singular planes eliminates all finite and all noncentral infinite gaps.
The singular set is either just the origin or exactly the whole polar axis. -/
theorem original_companion_spread_bounds_force_the_origin_or_the_entire_true_singular_axis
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

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (bounds:∀c:ℝ,c≠0→c • m∈S→OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m c):
    S={0} ∨ S=range (fun t:ℝ=>t • m):=by
  let J:Set ℝ:={q|q • m∈S}
  obtain ⟨interval,_⟩:=original_companion_spread_bounds_on_nonzero_planes_force_a_connected_singular_axis s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf K Y R ck rc ru ro companion bounds
  obtain ⟨closed,org,spatial,_⟩:=raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A blowup regular hits outside axis fp conf
  have rotates:halfTurnY_E3 m= -m:=by
    rcases axis with rfl|rfl <;> apply PiLp.ext <;> intro j <;> fin_cases j <;> simp [halfTurnY_E3,halfTurnY,e1,e3,coordinateToEuclidean]
  have sym(q:ℝ):-q∈J↔q∈J:=by
    obtain ⟨_,_,_,_,_,_,_,ys⟩:=paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
    have :=ys (q • m)
    rw [map_smul,rotates,smul_neg,←neg_smul] at this
    exact this
  rcases real_closed_symmetric_interval_has_a_positive_terminal_face_or_is_trivial (J:=J) closed org interval sym with only|all|gap
  · left
    change S=(fun t:ℝ=>t • m) '' J at spatial
    simpa only [only,image_singleton,zero_smul] using spatial
  · right
    change S=(fun t:ℝ=>t • m) '' J at spatial
    simpa only [all,image_univ] using spatial
  · obtain ⟨c,t,cp,cj,tj,half⟩:=gap
    obtain ⟨T,bounded⟩:=bounds c cp.ne' cj
    have half':connectedComponentIn {q:ℝ|q • m∉S} t={q:ℝ|0<(1:ℝ)*(q-c)}:=by
      change connectedComponentIn Jᶜ t=_
      rw [half]
      ext x
      simp only [mem_Ioi,mem_ofPred_eq,one_mul,sub_pos]
    obtain ⟨u,big,q,z,qa,za,ql,zl,qr,zr,p,w,cq,cz,cv⟩:=
      raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face s horizontal vertical finer shrinks A
        blowup regular hits outside hs normal hS no axis fp conf tj (Or.inl rfl) half' K Y R ck rc ru ro companion T
    exact False.elim ((not_le_of_gt big) (bounded q z qa za ql zl qr zr p w cq cz u cv))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_companion_spread_bounds_force_the_origin_or_the_entire_true_singular_axis
