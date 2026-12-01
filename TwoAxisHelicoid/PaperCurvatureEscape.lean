import TwoAxisHelicoid.PaperEndMultiGraphs
import TwoAxisHelicoid.EmbeddedCurvaturePointPicking

/-! Curvature blow-up and multigraph production for the raw paper surface.
These statements have no asymptotic or two-axis hypothesis. In particular the
unbounded-curvature branch produces graphs rather than declaring that branch
impossible. A further geometric argument is needed to finish the end theorem. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function
open scoped ContDiff Manifold RealInnerProductSpace

/-- A failure of a global bound for the actual curvature escapes every ambient
compact set. Properness and continuous actual curvature supply the compact-set
bound, so no escape assumption is added. -/
theorem paper_unbounded_curvature_escapes (s : PaperSurface)
    (unbounded : ¬ ∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q ≤ K) :
    ∀ A K : ℝ, ∃ q : s.carrier, A ≤ ‖coordinateToEuclidean (s.position q)‖ ∧
      K < surfaceCurvatureScale s.position q := by
  intro A K
  let X := coordinateToEuclidean ∘ s.position
  have embedding : IsClosedEmbedding X :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have continuous := surfaceCurvatureScale_continuous s.regular_charts s.minimal
  have compact := embedding.isProperMap.isCompact_preimage (isCompact_closedBall (0 : E3) (max A 0))
  obtain ⟨D,bound⟩ := compact.bddAbove_image continuous.continuousOn
  by_contra! none
  apply unbounded
  refine ⟨max D K,fun q => ?_⟩
  by_cases near : ‖X q‖ ≤ max A 0
  · exact (bound (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr near))).trans (le_max_left _ _)
  · have far : A ≤ ‖X q‖ := (le_max_left A 0).trans (not_le.mp near).le
    exact (none q far).trans (le_max_right _ _)

/-- Every required controlled curvature pair is supplied by ordinary point
selection in the unbounded branch. Its scale can be chosen at most `1`; its
center escapes any prescribed ambient radius. -/
theorem paper_unbounded_curvature_pairs (s : PaperSurface)
    (unbounded : ¬ ∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q ≤ K)
    {C : ℝ} (Cp : 0 < C) (A : ℝ) :
    ∃ (p : s.carrier) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
      A ≤ ‖coordinateToEuclidean (s.position p)‖ ∧
      2 * surfaceCurvatureScale s.position p ^ 2 = C ^ 2 / r ^ 2 ∧
      ∀ q : s.carrier,
        dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) ≤ r →
        surfaceCurvatureScale s.position q ≤ 2 * surfaceCurvatureScale s.position p := by
  let X := coordinateToEuclidean ∘ s.position
  let κ := surfaceCurvatureScale s.position
  have embedding : IsClosedEmbedding X :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨q,far,large⟩ := paper_unbounded_curvature_escapes s unbounded (A+2) (C+1)
  have κqp : 0 < κ q := by dsimp [κ]; linarith
  obtain ⟨p,t,tp,t1,distance,_,scale,κpp,control⟩ := closed_embedding_linear_point_selection
    embedding (surfaceCurvatureScale_continuous s.regular_charts s.minimal) q
    (show (0 : ℝ) < 1 by norm_num) κqp
  have product : C < t*κ p := by
    have scale1 : κ q ≤ t*κ p := by simpa only [one_mul] using scale
    have big : C+1 < t*κ p := large.trans_le scale1
    linarith
  have rootpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have rootsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have rootone : 1 ≤ Real.sqrt 2 := by nlinarith
  let r := C/(Real.sqrt 2*κ p)
  have rp : 0 < r := div_pos Cp (mul_pos rootpos κpp)
  have rt : r ≤ t := by
    apply (div_le_iff₀ (mul_pos rootpos κpp)).mpr
    have mono := mul_le_mul_of_nonneg_right rootone (mul_nonneg tp.le κpp.le)
    nlinarith only [product,mono]
  have farp : A ≤ ‖X p‖ := by
    change A+2 ≤ ‖X q‖ at far
    have tri := norm_sub_norm_le (X q) (X p)
    rw [← dist_eq_norm,dist_comm] at tri
    norm_num at distance
    linarith
  refine ⟨p,r,rp,rt.trans t1,farp,?_,fun y hy => control y (hy.trans rt)⟩
  change 2 * κ p ^ 2 = C ^ 2 / (C/(Real.sqrt 2*κ p)) ^ 2
  field_simp [Cp.ne',rootpos.ne',κpp.ne']
  nlinarith only [rootsq]

/-- The raw paper hypotheses give this genuine geometric alternative: globally
bounded actual curvature, or arbitrarily far actual embedded `N`-valued graphs
for every desired positive slope tolerance and every finite number of sheets.
It does not assert a common limiting direction for those graphs. -/
theorem paper_curvature_or_far_multigraphs (s : PaperSurface) :
    (∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q ≤ K) ∨
    (∀ {Ω ε : ℝ} {N : ℕ}, 1 < Ω → 0 < ε → 0 < N → ∀ A : ℝ,
      ∃ (p : s.carrier) (ρ : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
        (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
        A ≤ ‖coordinateToEuclidean (s.position p)‖ ∧ 0 < ρ ∧
        AlmostFlatMultigraph (fun q => s.position q-s.position p)
          (surfaceCurvatureScale s.position) T Ψ u ρ (Ω*ρ) α N ε ∧
        InjOn Ψ (almostFlatLogRegion ρ (Ω*ρ) α N)) := by
  by_cases bounded : ∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q ≤ K
  · exact Or.inl bounded
  right
  intro Ω ε N Ωp εp Np A
  obtain ⟨C,lo,hi,C1,_,_,_,graphs⟩ := paper_end_blowup_pair_multigraph Ωp εp Np
  obtain ⟨B,_,graphs⟩ := graphs s
  obtain ⟨p,r,rp,r1,far,value,control⟩ :=
    paper_unbounded_curvature_pairs s bounded (lt_of_lt_of_le zero_lt_one C1) (max A (B+5))
  have farB : B+5*r ≤ ‖coordinateToEuclidean (s.position p)‖ := by
    linarith [(le_max_right A (B+5)).trans far]
  obtain ⟨ρ,T,Ψ,u,α,ρp,_,_,graph,injective⟩ := graphs p r rp farB value control
  exact ⟨p,ρ,T,Ψ,u,α,(le_max_left _ _).trans far,ρp,graph,injective⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_unbounded_curvature_escapes
#print axioms TwoAxisHelicoid.Paper.paper_unbounded_curvature_pairs
#print axioms TwoAxisHelicoid.Paper.paper_curvature_or_far_multigraphs
