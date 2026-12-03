import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.PaperIntrinsicThinCutoffFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Manifold Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem

/-- The physical cutoff gradient term vanishes off its genuine Euclidean
transition shell and is uniformly bounded there, on the entire raw surface. -/
theorem PaperSurface.thin_cutoff_shell_action (s:PaperSurface) {R t C:ℝ}
    (rp:0<R) (ht:1<t) (bd:∀ u:ℝ,|deriv (thinRadialProfile t ht) u|≤C):
    let X:=coordinateToEuclidean ∘ s.position
    let B: Set s.carrier:={p| R≤‖X p‖ ∧ ‖X p‖≤t*R}
    ∀ p, -(tangentSectionAction (I:=𝓘(ℝ,ℂ))
      (gradG s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩)
      (fun p=>thinRadialProfile t ht (‖X p‖^2/R^2)) p) ≤ B.indicator (fun _=>4*C/R^2) p := by
  classical
  intro X B p
  let f:=fun p=>thinRadialProfile t ht (‖X p‖^2/R^2)
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have fd:=s.thin_radial_profile_cutoff rp ht
  obtain ⟨_,_,_,_,charts⟩:=s.raw_normal_with_physical_harmonic_parameters
  by_cases i:p∈B
  · rw [indicator_of_mem i]
    obtain ⟨q,z,src,eq,data,_⟩:=charts p
    have h:=s.thin_cutoff_intrinsic_flux_on_parameter rp ht bd q src (data z src).1 (data z src).2.1 (data z src).2.2
    rw [eq] at h
    exact (neg_le_abs _).trans h
  · rw [indicator_of_notMem i]
    have germ:∃ c:ℝ,f =ᶠ[𝓝 p] (fun _=>c) := by
      by_cases small:‖X p‖<R
      · refine ⟨1,?_⟩
        filter_upwards [cx.norm.continuousAt.eventually_lt_const small] with u hu
        exact fd.2.2.2.1 u hu.le
      · have far:t*R<‖X p‖:=lt_of_not_ge (fun up=>i ⟨le_of_not_gt small,up⟩)
        have outside:p∉tsupport f:=by
          intro mem
          have near:=fd.2.2.2.2 mem
          exact far.not_ge (mem_closedBall_zero_iff.mp near)
        exact ⟨0,notMem_tsupport_iff_eventuallyEq.mp outside⟩
    obtain ⟨c,e⟩:=germ
    let V:=gradG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩
    have vanish:tangentSectionAction (I:=𝓘(ℝ,ℂ)) V f p=0:=by
      change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f p (V p)=0
      rw [e.mfderiv_eq]
      simp
    change -(tangentSectionAction (I:=𝓘(ℝ,ℂ)) V f p) ≤ (0:ℝ)
    rw [vanish,neg_zero]
end TwoAxisHelicoid.Paper
