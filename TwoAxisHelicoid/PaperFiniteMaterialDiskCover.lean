import TwoAxisHelicoid.PaperMarkedWeakAreaWindows

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- Choose concentric inner and outer material disks. The inner disks
cover the test support and the larger disks retain the prescribed local
property, with compact closure still inside the original parameter domain. -/
theorem finite_material_disk_cover {K Ω : Set ℂ} (kc : IsCompact K) (sub : K ⊆ Ω)
    (P : Set ℂ → Prop)
    (localP : ∀ z ∈ Ω, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
      ∀ W : Set ℂ, IsOpen W → IsCompact (closure W) → closure W ⊆ U → P W) :
    ∃ J : Finset K, ∃ r : K → ℝ, (∀ z, 0 < r z) ∧
      K ⊆ ⋃ i ∈ J, ball i.val (r i) ∧
      ∀ i ∈ J, closedBall i.val (2*r i) ⊆ Ω ∧ P (ball i.val (2*r i)) := by
  classical
  have step (x : K) : ∃ r : ℝ, 0 < r ∧ closedBall x.val (2*r) ⊆ Ω ∧ P (ball x.val (2*r)) := by
    obtain ⟨U,ou,xu,uΩ,windows⟩ := localP x.val (sub x.property)
    obtain ⟨d,dp,small⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds xu)
    have rad : 2*(d/4) < d := by linarith
    have radius : 0 < 2*(d/4) := by positivity
    have inside : closedBall x.val (2*(d/4)) ⊆ U := (closedBall_subset_ball rad).trans small
    refine ⟨d/4, by positivity, inside.trans uΩ, windows _ isOpen_ball ?_ ?_⟩
    · rw [closure_ball _ radius.ne']
      exact isCompact_closedBall _ _
    · rwa [closure_ball _ radius.ne']
  choose r positive inside property using step
  obtain ⟨J,cover⟩ := kc.elim_finite_subcover (fun i : K => ball i.val (r i))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (positive _)⟩)
  exact ⟨J,r,positive,cover,fun i _ => ⟨inside i,property i⟩⟩

/-- Finitely many material charts can all use one seed tolerance and one
eventual set of original surface indices, including an empty cover. -/
theorem finite_material_chart_threshold {I J : Type*} [Finite I] {l : Filter J}
    (P : I → J → ℝ → Prop)
    (mono : ∀ i j, ∀ d e : ℝ, d ≤ e → P i j e → P i j d)
    (localP : ∀ i, ∃ d : ℝ, 0<d ∧ ∀ᶠ j in l, P i j d) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in l, ∀ i, P i j d := by
  classical
  choose e hp raw using localP
  have bounds : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, d < e i :=
    Filter.eventually_all.mpr fun i => nhdsWithin_le_nhds (Iio_mem_nhds (hp i))
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0<d := self_mem_nhdsWithin
  obtain ⟨d,dp,small⟩ := (pos.and bounds).exists
  refine ⟨d,dp,?_⟩
  filter_upwards [Filter.eventually_all.mpr raw] with j all i
  exact mono i j d (e i) (small i).le (all i)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_material_disk_cover
#print axioms TwoAxisHelicoid.Paper.finite_material_chart_threshold
