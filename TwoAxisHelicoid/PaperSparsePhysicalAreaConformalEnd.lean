import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.PaperPhysicalThinEnergyBallBound
import TwoAxisHelicoid.PaperFiniteOriginalRadialEnergyTail
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal

/-- Arbitrarily remote annuli of any single fixed relative thickness and bounded normalized
physical area suffice for the actual one-point conformal compactification. -/
theorem paper_construction_2_9_part_2_of_sparse_bounded_area_shells
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) {t C:ℝ} (th:1<t)
    (sparse:∃ᶠ R:ℝ in atTop,s.physicalRiemannianArea
      {q|R≤‖coordinateToEuclidean (s.position q)‖ ∧ ‖coordinateToEuclidean (s.position q)‖≤t*R}≤ENNReal.ofReal (C*R^2)):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let X:=coordinateToEuclidean ∘ s.position
  let μ:=s.physicalRiemannianArea
  let ν:=μ.withDensity (fun q=>ENNReal.ofReal (regularizedPhysicalRadialTilt (X q) (N (X q))))
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨K,kp,bound⟩:=s.original_radial_energy_thin_ball_bound th (N ∘ X) nc unit orth
  choose R lg small using (fun n:ℕ=>frequently_atTop.mp sparse ((n:ℝ)+1))
  have esc:Tendsto R atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with n h
    exact (show a≤(n:ℝ)+1 from by linarith [show a≤(n:ℝ) from h]).trans (lg n)
  apply paper_construction_2_9_part_2_of_finite_original_radial_tilt s hs normal hS
  change ν univ<⊤
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=K*C))
  apply (finite_radial_energy_vanishes_on_escaping_original_patches ν X
    (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).measurable esc ENNReal.ofReal_lt_top ?_).1
  apply Eventually.of_forall
  intro n
  have rp:0<R n:=lt_of_lt_of_le (by positivity : 0<(n:ℝ)+1) (lg n)
  refine (bound _ rp).trans ((mul_le_mul_right (small n) _).trans ?_)
  rw [←ENNReal.ofReal_mul (div_nonneg kp (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp [rp.ne'])

/-- Failure of the given conformal structure to fill its end forces divergence of the
normalized original area on every fixed-ratio Euclidean shell. -/
theorem raw_every_shell_area_diverges_of_no_conformal_fill
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    ∀t:ℝ,1<t→∀C:ℝ,∀ᶠ R:ℝ in atTop,ENNReal.ofReal (C*R^2) <
      s.physicalRiemannianArea {q|R≤‖coordinateToEuclidean (s.position q)‖ ∧ ‖coordinateToEuclidean (s.position q)‖≤t*R}:=by
  intro t ht C
  by_contra h
  apply no
  apply paper_construction_2_9_part_2_of_sparse_bounded_area_shells s hs normal hS (C:=C) ht
  simpa only [Filter.Frequently,not_le] using h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_every_shell_area_diverges_of_no_conformal_fill
