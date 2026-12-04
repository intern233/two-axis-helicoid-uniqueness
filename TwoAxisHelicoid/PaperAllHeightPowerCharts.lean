import TwoAxisHelicoid.PaperEveryPlaneNoncompactComponent
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.LocalPower
import TwoAxisHelicoid.HarmonicImmersionReparametrization

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology Manifold
noncomputable section

/-- A nonconstant harmonic height at a manifold point has a translated
real-part power chart of positive degree, including its critical points. -/
theorem local_power_chart_of_harmonic_height {X : Type*} [TopologicalSpace X]
    (h : X → ℝ) (p : X) (d : OpenPartialHomeomorph X ℂ) (ps : p ∈ d.source)
    (harm : HarmonicAt (h ∘ d.symm) (d p)) (maximum : ¬ IsLocalMax h p) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (m : ℕ), 0 < m ∧ p ∈ e.source ∧ e p = 0 ∧
      ∀ᶠ q in 𝓝 p, h q = h p + (e q ^ m).re := by
  let f := h ∘ d.symm
  obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp ((isOpen_setOfPred_harmonicAt (f:=f)).mem_nhds harm)
  have region : HarmonicOnNhd f (Metric.ball (d p) r) := fun w hw => ball hw
  obtain ⟨H,an,equals⟩ := region.exists_analyticOnNhd_ball_re_eq
  have near : ∀ᶠ q in 𝓝 p, d q ∈ Metric.ball (d p) r :=
    (d.continuousAt ps).eventually (ball_mem_nhds _ rp)
  have heq : ∀ᶠ q in 𝓝 p, (H (d q)).re = h q := by
    filter_upwards [near,d.open_source.mem_nhds ps] with q hq qs
    simpa only [f,Function.comp_apply,d.left_inv qs] using equals hq
  have center := heq.self_of_nhds
  have nonc : ¬ ∀ᶠ z in 𝓝 (d p), H z = H (d p) := by
    intro con
    apply maximum
    filter_upwards [heq,(d.continuousAt ps).eventually con] with q eq same
    exact ((eq.symm.trans (congrArg Complex.re same)).trans center).le
  obtain ⟨m,u,mp,us,uz,_,_,model⟩ := Complex.exists_local_homeomorph_pow_of_analytic
    (an _ (mem_ball_self rp)) nonc
  refine ⟨d.trans u,m,mp,⟨ps,us⟩,uz,?_⟩
  filter_upwards [heq,(d.continuousAt ps).eventually (u.open_source.mem_nhds us)] with q eq inside
  change h q = h p + (u (d q) ^ m).re
  rw [← eq,model (d q) inside,Complex.add_re,center]

/-- The power chart is built for each point of each actual height on the
original once-punctured torus in every physical frame. -/
theorem PaperSurface.all_height_power_charts (s : PaperSurface) (F : HelicoidSpatialFrame)
    (p : s.carrier) :
    ∃ (e : OpenPartialHomeomorph s.carrier ℂ) (m : ℕ), 0 < m ∧ p ∈ e.source ∧ e p = 0 ∧
      ∀ᶠ q in 𝓝 p, F.homeo (s.position q) 2 = F.homeo (s.position p) 2 + (e q ^ m).re := by
  obtain ⟨S,manifold,charts,_,_,_⟩ := s.frame_height_critical_local_data F
  let _ := S
  let e := chartAt ℂ p
  have ps : p ∈ e.source := mem_chart_source ℂ p
  apply local_power_chart_of_harmonic_height _ p e ps _ (s.frame_height_no_local_max F p)
  exact (charts e (chart_mem_atlas ℂ p) _ (e.map_source ps)).1 2

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.all_height_power_charts

