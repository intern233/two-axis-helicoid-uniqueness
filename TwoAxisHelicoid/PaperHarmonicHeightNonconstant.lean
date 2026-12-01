import TwoAxisHelicoid.PaperHarmonicCotangentDifferential
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! A nonconstant actual height on a connected Riemann surface has a
nonzero (1,0)-differential. The conclusion concerns the real manifold
derivative; no nonzero differential is inserted as an assumption. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle InnerProductSpace Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [PreconnectedSpace Y]
variable (X : Y → Fin 3 → ℝ)
  (harmonic : ∀ q : Y,∀ z∈(chartAt ℂ q).target,∀ j : Fin 3,
    HarmonicAt (fun w=>X ((chartAt ℂ q).symm w) j) z)

include harmonic in
theorem harmonicSurface_height_nonzero
    (nonconstant : ¬∃ a : ℝ,∀ b : Y,X b 2=a) :
    (fun b=>surfacePartialX X b 2)≠0 := by
  intro hz
  have zero (q : Y) (z : ℂ) (hzt : z∈(chartAt ℂ q).target) :
      scalarComplexCoefficient (fun w=>X ((chartAt ℂ q).symm w) 2) z=0 := by
    let c:=chartAt ℂ q
    have h:=harmonicSurfacePartialX_chart_coefficient X harmonic q (c.symm z) (c.map_target hzt) 2
    have ze : surfacePartialX X (c.symm z) 2=0:=congrFun hz (c.symm z)
    rw [ze,c.right_inv hzt] at h
    change 0=scalarComplexCoefficient (fun w=>X (c.symm w) 2) z/2 at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right (by norm_num)
  have lc : IsLocallyConstant (fun b=>X b 2) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro q
    let c:=chartAt ℂ q
    have hq : q∈c.source:=mem_chart_source ℂ q
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hq))
    let f : ℂ → ℝ:=fun z=>X (c.symm z) 2
    have df (z : ℂ) (hz : z∈ball (c q) r) : DifferentiableAt ℝ f z:=
      (_root_.HarmonicAt.analyticAt (harmonic q z (sub hz) 2)).differentiableAt
    have dz (z : ℂ) (hz : z∈ball (c q) r) : fderiv ℝ f z=0 := by
      rw [(scalarComplexCoefficient_hasFDerivAt (df z hz)).fderiv,zero q z (sub hz)]
      ext v
      simp [realCoefficientDerivative]
    have eq (z : ℂ) (hz : z∈ball (c q) r) : f z=f (c q) :=
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (c q) r).isPreconnected
        (fun z hz=>(df z hz).differentiableWithinAt) (fun z hz=>dz z hz) hz (mem_ball_self rp)
    filter_upwards [c.open_source.mem_nhds hq,(c.continuousAt hq).eventually (ball_mem_nhds (c q) rp)] with y hy hb
    have h:=eq (c y) hb
    change X (c.symm (c y)) 2=X (c.symm (c q)) 2 at h
    simpa only [c.left_inv hy,c.left_inv hq] using h
  obtain ⟨a,ha⟩:=lc.exists_eq_const
  exact nonconstant ⟨a,fun b=>congrFun ha b⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonicSurface_height_nonzero
