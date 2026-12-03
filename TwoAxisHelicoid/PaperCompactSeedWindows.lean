import TwoAxisHelicoid.PaperRadialSheetNeighborhoods
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

/-- Local charts with arbitrarily accurate sheet continuation yield a common strictly positive width on any compact subset. The width is chosen before the required error. The eventual indices and starting tolerance are shared by all centers. -/
theorem compact_uniform_sheet_windows {ι Z:Type*} [PseudoMetricSpace Z] {l:Filter ι}
    {E:ι→Type*} [∀ i,TopologicalSpace (E i)] (F:∀ i,E i→Z) (error:∀ i,E i→ℝ)
    {K:Set Z} (cK:IsCompact K)
    (near:∀ x∈K,∃ U:Set Z,IsOpen U ∧ x∈U ∧ ∀ ε>0,∃ δ:ℝ,0<δ ∧
      ∀ᶠ i in l,∀ p:E i,F i p∈U → error i p<δ → ∃ G:Z→E i,
      ContinuousOn G U ∧ G (F i p)=p ∧ ∀ z∈U,F i (G z)=z ∧ error i (G z)<ε) :
    ∃ w:ℝ,0<w ∧ ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ p:E i,F i p∈K → error i p<δ →
      ∃ G:Z→E i,ContinuousOn G (ball (F i p) w) ∧ G (F i p)=p ∧
        ∀ z∈ball (F i p) w,F i (G z)=z ∧ error i (G z)<ε := by
  classical
  choose U op mem win using fun x:K=>near x x.2
  have cover:K⊆⋃ j:K,U j:=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem _⟩
  obtain ⟨T,fincover⟩:=cK.elim_finite_subcover U op cover
  have cov:K⊆⋃ j:T,U j.1:=by
    intro x hx
    obtain ⟨z,hz,inside⟩:=mem_iUnion₂.mp (fincover hx)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,inside⟩
  obtain ⟨w,wp,width⟩:=lebesgue_number_lemma_of_metric cK (fun j:T=>op j.1) cov
  refine ⟨w,wp,?_⟩
  intro ε ep
  choose d pos actual using fun j:T=>win j.1 ε ep
  have small:∀ᶠ δ in 𝓝[>] (0:ℝ),∀ j:T,δ<d j:=Filter.eventually_all.mpr (fun j=>nhdsWithin_le_nhds (Iio_mem_nhds (pos j)))
  have gt:∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ:=self_mem_nhdsWithin
  obtain ⟨δ,dp,ds⟩:=(gt.and small).exists
  refine ⟨δ,dp,?_⟩
  filter_upwards [Filter.eventually_all.mpr actual] with i hi p pk close
  obtain ⟨j,contained⟩:=width (F i p) pk
  obtain ⟨G,cG,center,value⟩:=hi j p (contained (mem_ball_self wp)) (close.trans (ds j))
  exact ⟨G,cG.mono contained,center,fun z hz=>value z (contained hz)⟩

end TwoAxisHelicoid.Paper
