import TwoAxisHelicoid.EmbeddedTorusChartReflection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

theorem punctured_torus_cover_germ {E : Type*} {L : PeriodPair}
    {Y : PuncturedPeriodTorus L → E} {X : ℂ → E}
    (cover : ∀ z,∀ hz : z∉L.lattice,
      Y ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩=X z)
    {z : ℂ} (hz : z∉L.lattice) :
    ∃ (q : PuncturedPeriodTorus L) (k : ℂ),q.1=periodTorusProjection L z ∧
      z+k=chartAt ℂ q q ∧ X =ᶠ[𝓝 z] (fun w => Y ((chartAt ℂ q).symm (w+k))) := by
  let q : PuncturedPeriodTorus L :=
    ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩
  let c:=chartAt ℂ q
  let k:=c q-z
  have uk : z+k=c q := by dsimp [k];ring
  have hk : k∈L.lattice := (periodTorusProjection_eq_iff L z (c q)).mp
    (puncturedPeriodTorus_chart_representative L q).symm
  have hu : ContinuousAt (fun w : ℂ => w+k) z := continuousAt_id.add continuousAt_const
  refine ⟨q,k,rfl,uk,?_⟩
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
    hu.eventually (uk.symm ▸ punctured_chart_projects L q)] with w hw hwu
  have eq : c.symm (w+k)=
      ⟨periodTorusProjection L w,fun h => hw ((periodTorusProjection_eq_zero L w).mp h)⟩ := by
    apply Subtype.ext
    rw [hwu]
    exact periodTorusProjection_add_lattice L w k hk
  change X w=Y (c.symm (w+k))
  rw [eq,cover w hw]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_torus_cover_germ
