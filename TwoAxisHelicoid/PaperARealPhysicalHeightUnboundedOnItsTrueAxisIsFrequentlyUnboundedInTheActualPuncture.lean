import TwoAxisHelicoid.ArbitraryTorusHeightPole
import TwoAxisHelicoid.MarkedTorusPunctureCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- Unboundedness of a true continuous material height forces frequently
unbounded values in any actual punctured end coordinate. -/
theorem any_unbounded_material_height_is_frequently_unbounded_in_its_genuine_puncture
    {M:Type*}[TopologicalSpace M](E:PuncturedComplexEnd M)(h:M→ℝ)(ch:Continuous h)
    (unbounded:∀b:ℝ,∃q:M,b<h q)(H:ℂ→ℂ)
    (meas:∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).re=h (E.coord.symm z)):
    ∀K:ℝ,∃ᶠ z in 𝓝[≠] (0:ℂ),K<‖H z‖:=by
  have src:∀ᶠ q in cocompact M,q∈E.coord.source:=by simpa using E.compact_core.compl_mem_cocompact
  have esc:Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono fun _ hx=>E.coord_ne_zero hx⟩
  intro K
  by_contra bounded
  have bd:∀ᶠ z in 𝓝[≠] (0:ℂ),‖H z‖≤K:=by simpa only [Filter.Frequently,not_not,not_lt] using bounded
  have outside:∀ᶠ q in cocompact M,h q≤K:=by
    filter_upwards [esc.eventually (meas.and bd),src] with q hq qs
    have m:=hq.1
    rw [E.coord.left_inv qs] at m
    exact m ▸ (Complex.re_le_norm _).trans hq.2
  obtain ⟨L,compact,away⟩:=mem_cocompact.mp outside
  obtain ⟨b,bnd⟩:=(compact.image ch).bddAbove
  obtain ⟨q,large⟩:=unbounded (max K b)
  by_cases inside:q∈L
  · exact (not_lt_of_ge (bnd (mem_image_of_mem h inside))) ((le_max_right K b).trans_lt large)
  · exact (not_lt_of_ge (away inside)) ((le_max_left K b).trans_lt large)

/-- Applying the natural affine uniformizer carries true height escape
all the way into the lattice parameter used by the two Schwarz actions. -/
theorem any_unbounded_true_torus_height_is_frequently_unbounded_in_its_actual_affine_lattice_coordinate
    (L:PeriodPair)(h:PuncturedPeriodTorus L→ℝ)(ch:Continuous h)(unbounded:∀b:ℝ,∃q,b<h q)
    (H:ℂ→ℂ)(meas:∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).re=puncturedTorusPullback L h z):
    ∀K:ℝ,∃ᶠ z in 𝓝[≠] (0:ℂ),K<‖H z‖:=by
  obtain ⟨E,proj⟩:=marked_torus_puncture_coordinate L
  apply any_unbounded_material_height_is_frequently_unbounded_in_its_genuine_puncture E h ch unbounded H
  filter_upwards [meas,punctured_lattice_regular_near_zero L,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z hz reg nz small
  have eq:E.coord.symm z=puncturedPlaneProjection L ⟨z,reg⟩:=Subtype.ext (proj z (E.mem_target_of_ball_ne small nz))
  simpa only [eq,puncturedTorusPullback,reg,not_false_eq_true,dite_eq_left] using hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_unbounded_material_height_is_frequently_unbounded_in_its_genuine_puncture
#print axioms TwoAxisHelicoid.Paper.any_unbounded_true_torus_height_is_frequently_unbounded_in_its_actual_affine_lattice_coordinate
