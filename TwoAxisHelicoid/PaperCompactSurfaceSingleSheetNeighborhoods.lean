import TwoAxisHelicoid.PaperUniqueNearestContinuous
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
noncomputable section

/-- A fixed compact set inherits the eventual property on a single open
neighborhood when each of its points has such a neighborhood. -/
theorem compact_eventual_physical_neighborhood {X ι:Type*} [MetricSpace X] {l:Filter ι} {K:Set X}
    (compact:IsCompact K) (H:ι→X→Prop)
    (localData:∀ x∈K,∃ r:ℝ,0<r ∧ ∀ᶠ j in l,∀ y∈ball x r,H j y) :
    ∃ U:Set X,IsOpen U ∧ K⊆U ∧ ∀ᶠ j in l,∀ y∈U,H j y := by
  classical
  choose r rp data using (show ∀ x:K,∃ r:ℝ,0<r ∧ ∀ᶠ j in l,∀ y∈ball (x:X) r,H j y from fun x=>localData x x.property)
  obtain ⟨t,cover⟩:=compact.elim_finite_subcover (fun x:K=>ball (x:X) (r x))
    (fun _=>isOpen_ball) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp _)⟩)
  refine ⟨⋃ x∈t,ball (x:X) (r x),isOpen_biUnion (fun _ _=>isOpen_ball),cover,?_⟩
  have all:∀ᶠ j in l,∀ x∈t,∀ y∈ball (x:X) (r x),H j y:=
    (Filter.eventually_all_finset t).mpr (fun x _=>data x)
  filter_upwards [all] with j good
  intro y hy
  rcases mem_iUnion₂.mp hy with ⟨x,hx,near⟩
  exact good x hx y near

/-- Uniform spatial approximation of a compact portion of a true set
limit by the original images, from pointwise hit neighborhoods alone. -/
theorem compact_physical_hits_uniform {X M ι:Type*} [MetricSpace X] {l:Filter ι} {K:Set X}
    (compact:IsCompact K) (Y:ι→M→X)
    (hits:∀ x∈K,∀ V∈𝓝 x,∀ᶠ j in l,∃ p:M,Y j p∈V) {ε:ℝ} (ep:0<ε) :
    ∀ᶠ j in l,∀ x∈K,∃ p:M,dist (Y j p) x<ε := by
  obtain ⟨U,_,subset,all⟩:=compact_eventual_physical_neighborhood compact (fun j x=>∃ p:M,dist (Y j p) x<ε) (by
    intro x hx
    refine ⟨ε/2,half_pos ep,?_⟩
    filter_upwards [hits x hx (ball x (ε/2)) (ball_mem_nhds x (half_pos ep))] with j somePoint
    obtain ⟨p,hp⟩:=somePoint
    intro y hy
    refine ⟨p,?_⟩
    have d:=dist_triangle (Y j p) x y
    have nearX:=mem_ball.mp hp
    have nearY:=mem_ball.mp hy
    rw [dist_comm x y] at d
    linarith)
  exact all.mono fun _ h x hx=>h x (subset hx)
end
end TwoAxisHelicoid.Paper
