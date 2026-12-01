import TwoAxisHelicoid.PaperBiholomorphicImmersionCharts
import TwoAxisHelicoid.EmbeddedTorusChartReflection

/-! Harmonic regular conformality on the actual lattice cover follows from
the actual quotient charts, with no assumed analytic covering immersion. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1500000

theorem punctured_torus_cover_harmonic {L : PeriodPair}
    {Y : PuncturedPeriodTorus L → Fin 3 → ℝ} {X : ℂ → Fin 3 → ℝ}
    (charts : ∀ c∈atlas ℂ (PuncturedPeriodTorus L),HarmonicImmersionChart Y c)
    (cover : ∀ z,∀ hz : z∉L.lattice,
      Y ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩=X z)
    {z : ℂ} (hz : z∉L.lattice) :
    (∀ j,HarmonicAt (fun w => X w j) z) ∧ ConformalCoordinateDerivatives X z ∧
      Function.Injective (fderiv ℝ X z) := by
  let q : PuncturedPeriodTorus L :=
    ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩
  let c:=chartAt ℂ q
  let k:=c q-z
  let u : ℂ → ℂ:=fun w => w+k
  have uk : u z=c q := by dsimp [u,k]; ring
  have hk : k∈L.lattice := (periodTorusProjection_eq_iff L z (c q)).mp
    (puncturedPeriodTorus_chart_representative L q).symm
  have hu : AnalyticAt ℂ u z := analyticAt_id.add analyticAt_const
  have hd : deriv u z≠0 := by
    have h : HasDerivAt u 1 z := (hasDerivAt_id z).add_const k
    rw [h.deriv]
    exact one_ne_zero
  have ut : u z∈c.target := uk ▸ c.map_source (mem_chart_source ℂ q)
  obtain ⟨hh,hc,hi⟩ := charts c (chart_mem_atlas ℂ q) (u z) ut
  obtain ⟨hh',hc',hi'⟩ := harmonic_immersion_reparametrization hh hc hi hu hd
  have he : X =ᶠ[𝓝 z] (Y ∘ c.symm) ∘ u := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      hu.continuousAt.eventually (uk.symm ▸ punctured_chart_projects L q)] with w hw hwu
    have eq : c.symm (u w)=
        ⟨periodTorusProjection L w,fun h => hw ((periodTorusProjection_eq_zero L w).mp h)⟩ := by
      apply Subtype.ext
      rw [hwu]
      exact periodTorusProjection_add_lattice L w k hk
    change X w=Y (c.symm (u w))
    rw [eq,cover w hw]
  refine ⟨fun j => (harmonicAt_congr_nhds (he.fun_comp (fun v => v j))).mpr (hh' j),
    hc'.congr he.symm,?_⟩
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact hi'

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_torus_cover_harmonic
