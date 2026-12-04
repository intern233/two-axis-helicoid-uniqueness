import TwoAxisHelicoid.PaperSpinCompactMorsePerturbation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Filter Metric InnerProductSpace
open scoped Topology ContDiff Manifold Gradient
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def spinSurfaceRegularAt (f : Y→ℝ) (y : Y) : Prop :=
  ∃ a:Y, y∈(chartAt ℂ a).source ∧
    let c:=chartAt ℂ a
    fderiv ℝ (f ∘ c.symm) (c y)≠0

theorem spin_surface_family_regular_open (G : P→Y→ℝ)
    (smooth : ∀ (a:Y) (p:P) z,z∈(chartAt ℂ a).target →
      ContDiffAt ℝ ∞ (fun w : P × ℂ=>G w.1 ((chartAt ℂ a).symm w.2)) (p,z)) :
    IsOpen {w:P × Y | spinSurfaceRegularAt (G w.1) w.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨p,y⟩ ⟨a,ys,nz⟩
  let c:=chartAt ℂ a
  let F (w:P × ℂ) := G w.1 (c.symm w.2)
  let d (w:P × ℂ) := fderiv ℝ (fun z=>F (w.1,z)) w.2
  have ds : ContinuousAt d (p,c y) := (spin_family_spatial_fderiv_smooth (smooth a p (c y) (c.map_source ys))).continuousAt
  have coords : ContinuousAt (fun w : P × Y=>(w.1,c w.2)) (p,y) :=
    continuousAt_fst.prodMk ((c.continuousAt ys).comp continuousAt_snd)
  have ev : ∀ᶠ w : P × Y in 𝓝 (p,y),d (w.1,c w.2)≠0 :=
    (ds.comp_of_eq coords rfl) (isOpen_compl_singleton.mem_nhds nz)
  filter_upwards [ev,continuousAt_snd (p:=(p,y)) (c.open_source.mem_nhds ys)] with w hw hs
  exact ⟨a,hs,hw⟩

theorem spin_surface_compact_regular_stability (G : P→Y→ℝ)
    (smooth : ∀ (a:Y) (p:P) z,z∈(chartAt ℂ a).target →
      ContDiffAt ℝ ∞ (fun w : P × ℂ=>G w.1 ((chartAt ℂ a).symm w.2)) (p,z))
    {K : Set Y} (compact : IsCompact K) {p : P} (regular : ∀ y∈K,spinSurfaceRegularAt (G p) y) :
    ∀ᶠ q in 𝓝 p,∀ y∈K,spinSurfaceRegularAt (G q) y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let B := {w:P × K | ¬ spinSurfaceRegularAt (G w.1) (w.2:Y)}
  have inc : Continuous (fun w:P × K=>(w.1,(w.2:Y))) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have closed : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B (((spin_surface_family_regular_open G smooth).preimage inc).isClosed_compl)
  have absent : p∉Prod.fst '' B := by
    rintro ⟨⟨z,x⟩,bad,rfl⟩
    exact bad (regular x.val x.property)
  filter_upwards [closed.isOpen_compl.mem_nhds absent] with q hq
  intro y hy
  by_contra bad
  exact hq ⟨⟨q,⟨y,hy⟩⟩,bad,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_surface_compact_regular_stability
