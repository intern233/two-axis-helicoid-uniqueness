import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TwoAxisHelicoid.PaperHarmonicLowPlaqueChords
import TwoAxisHelicoid.DiskMobiusDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric InnerProductSpace
open scoped Topology

/-- Relative oscillation of a positive harmonic function in terms of
pseudohyperbolic distance, uniformly up to the boundary of the disk. -/
theorem positive_harmonic_pseudodisk_chord {h:ℂ→ℝ}
    (harm:HarmonicOnNhd h complexUnitDisk)(pos:∀z∈complexUnitDisk,0<h z)
    {a z:ℂ}(ha:a∈complexUnitDisk)(hz:z∈complexUnitDisk)
    (small:‖diskMobius a z‖≤1/4):
    |h z-h a|≤64*h a*‖diskMobius a z‖:=by
  obtain ⟨F,analytic,rep⟩:=harm.exists_analyticOnNhd_ball_re_eq
  have neg:=diskMobius_neg_mem ha
  let g:=h ∘ diskMobius (-a)
  have gh:HarmonicOnNhd g complexUnitDisk:=by
    intro w hw
    have ag:AnalyticAt ℂ (F ∘ diskMobius (-a)) w:=
      (analytic _ (diskMobius_mapsTo neg hw)).comp (diskMobius_analyticAt neg hw)
    have realH:=ag.harmonicAt.comp_CLM Complex.reCLM
    apply (harmonicAt_congr_nhds (f₁:=Complex.reCLM ∘ F ∘ diskMobius (-a)) (f₂:=g) ?_).mp realH
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact rep (diskMobius_mapsTo neg hv)
  have gp:∀w∈complexUnitDisk,0<g w:=fun w hw=>pos _ (diskMobius_mapsTo neg hw)
  have gr:= (positive_harmonic_disk_quarter_height_chords (d:=1) zero_lt_one gh gp).2
    0 (by simp) (diskMobius a z) (by simpa using small)
  simpa only [g,comp_apply,diskMobius_inverse ha hz,show diskMobius (-a) 0=a by simp [diskMobius],
    div_one,dist_zero_right] using gr

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_harmonic_pseudodisk_chord
