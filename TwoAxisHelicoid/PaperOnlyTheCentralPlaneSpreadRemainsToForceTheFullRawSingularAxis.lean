import TwoAxisHelicoid.PaperAllRawNonfillableSingularSetsAreTheActualPoleOrTheEntireTrueAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A bound on the central-plane axial conjugate spread for *one*
actual end companion suffices to force the whole singular axis. -/
theorem bounded_central_plane_companion_spread_alone_forces_the_entire_singular_axis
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
    (center:OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m 0):
    S=range (fun t:ℝ=>t • m):=by
  rcases no_fill_every_true_axial_singular_set_is_the_origin_or_the_whole_line s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf with origin|all
  · have mn:m≠0:=fun eq=>by simpa only [eq,norm_zero,zero_ne_one] using fp.1
    let G:Set ℝ:={q|q • m∉S}
    have gc(q:ℝ):q∈G↔q≠0:=by simp only [G,mem_ofPred_eq,origin,mem_singleton_iff,smul_eq_zero,mn,or_false]
    have g1:(1:ℝ)∈G:=(gc 1).mpr one_ne_zero
    have go:(0:ℝ)∉G:=fun hz=>(gc 0).mp hz rfl
    have positive:Ioi (0:ℝ)⊆G:=fun x xp=>(gc x).mpr xp.ne'
    have half:connectedComponentIn G 1=Ioi 0:=by
      ext x;constructor
      · intro xx
        by_contra bad
        have non:x≤0:=le_of_not_gt bad
        have pre:IsPreconnected (connectedComponentIn G 1):=isPreconnected_connectedComponentIn
        exact go (connectedComponentIn_subset G 1 (pre.Icc_subset xx (mem_connectedComponentIn g1) ⟨non,zero_le_one⟩))
      · exact fun xp=>isPreconnected_Ioi.subset_connectedComponentIn (show (1:ℝ)∈Ioi 0 from (zero_lt_one:(0:ℝ)<1)) positive xp
    have exactHalf:connectedComponentIn G 1={q:ℝ|0<(1:ℝ)*(q-0)}:=by
      rw [half];ext q;simp only [mem_Ioi,mem_ofPred_eq,one_mul,sub_zero]
    obtain ⟨T,bd⟩:=center
    obtain ⟨u,big,q,z,qa,za,ql,zl,qr,zr,p,w,cq,cz,cv⟩:=raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face
      s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS no axis fp conf g1 (Or.inl rfl) exactHalf K Y R ck rc ru ro companion T
    exact False.elim ((not_le_of_gt big) (bd q z qa za ql zl qr zr p w cq cz u cv))
  · exact all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_central_plane_companion_spread_alone_forces_the_entire_singular_axis
