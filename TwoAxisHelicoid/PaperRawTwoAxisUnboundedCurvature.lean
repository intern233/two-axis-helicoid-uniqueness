import TwoAxisHelicoid.PaperQuadraticOriginalAxisContradiction
import TwoAxisHelicoid.PaperOriginalAxesPlaneChoice
import TwoAxisHelicoid.TwoAxisQuadraticDecayDichotomy
import TwoAxisHelicoid.PuncturedMinimalUnitNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology 
open scoped Topology ContDiff RealInnerProductSpace

/-- On the original embedded minimal punctured torus with its two
coordinate lines, the radius times the curvature scale is unbounded
outside every compact ball. -/
theorem raw_two_axis_radius_curvature_unbounded
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (C R:ℝ) : ∃ q:s.carrier, R ≤ ‖coordinateToEuclidean (s.position q)‖ ∧
      C < ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q := by
  by_contra! bd
  let a₀(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have pos(n):0<a₀ n:=by dsimp [a₀];positivity
  have sh:Tendsto a₀ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,S,L,l,hm,_,_,_,_,finer,blowup,regular,hits,outside,⟨A⟩,_⟩:=
    paper_raw_blowdown_regular_atlas s a₀ pos sh
  have shrinks:=sh.comp hm.tendsto_atTop
  let C' := max C 1
  have cp:0<C':=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have quad(q:s.carrier)(hq:R ≤ ‖coordinateToEuclidean (s.position q)‖):
      ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q≤C':=
    (bd q hq).trans (le_max_left _ _)
  have iso:=quadratic_decay_implies_blowdown_S_subset_origin s cp quad (fun n=>pos (φ n)) shrinks blowup
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  rcases raw_isolated_axes_normal_plane_choice s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth with f | f
  · exact raw_quadratic_isolated_original_axis_impossible s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth e1 (Or.inl rfl) f cp quad
  · exact raw_quadratic_isolated_original_axis_impossible s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth e3 (Or.inr rfl) f cp quad

/-- A shrinking sequence of the original surface has a true singular
point on the unit sphere, together with the full regular atlas,
curvature concentration, set convergence, and exclusion data. -/
theorem raw_two_axis_has_unit_singular_blowdown
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    : ∃ (a : ℕ → ℝ) (S L : Set E3) (l : Ultrafilter ℕ),
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ IsClosed S ∧ IsClosed L ∧
      (0 : E3) ∈ S ∧ S ⊆ L ∧ (l : Filter ℕ) ≤ atTop ∧
      (∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V ∧
          B < surfaceCurvatureScale (fun w => a n • s.position w) q) ∧
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V) ∧
      (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∉ V) ∧
      Nonempty (BlowdownRegularAtlas s a l S L) ∧ (∃ x₀∈S,‖x₀‖=1) := by
  rcases paper_quadratic_decay_or_nonzero_blowdown_singularity s with ⟨C,_,R,_,bound⟩ | h
  · obtain ⟨q,hq,lt⟩:=raw_two_axis_radius_curvature_unbounded s horizontal vertical C R
    exact (lt.not_ge (bound q hq)).elim
  · exact h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_two_axis_radius_curvature_unbounded
#print axioms TwoAxisHelicoid.Paper.raw_two_axis_has_unit_singular_blowdown
