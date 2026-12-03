import TwoAxisHelicoid.ThirdAxisDiskFixed
import TwoAxisHelicoid.AntiholomorphicOpenDiskFixedPoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function TopologicalSpace
open scoped Topology ContDiff Manifold

private theorem third_axis_fixed_in_round_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (f : M ≃ₜ M) (inv : Involutive f) (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f)
    (e : OpenPartialHomeomorph M ℂ) (atlas : e ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (keep : ∀ x ∈ e.source, f x ∈ e.source)
    (nontriv : ∃ x ∈ e.source, f x ≠ x)
    (round : e.target = univ ∨ e.target = complexUnitDisk) :
    ∃! x : M, x ∈ e.source ∧ f x = x := by
  let F := e ∘ f ∘ e.symm
  have maps : MapsTo F e.target e.target := fun z hz => e.map_source (keep _ (e.map_target hz))
  have invol (z : ℂ) (hz : z ∈ e.target) : F (F z) = z := by
    dsimp only [F,Function.comp_apply]
    rw [e.left_inv (keep _ (e.map_target hz)),inv,e.right_inv hz]
  have analytic (z : ℂ) (hz : z ∈ e.target) : AnalyticAt ℂ F z := by
    exact ((contMDiffAt_of_mem_maximalAtlas atlas (keep _ (e.map_target hz))).comp z
      ((hol (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz))).contDiffAt.analyticAt
  have changed : ∃ z ∈ e.target, F z ≠ z := by
    obtain ⟨x,hx,ne⟩ := nontriv
    refine ⟨e x,e.map_source hx,?_⟩
    intro eq
    apply ne
    apply e.injOn (keep x hx) hx
    simpa only [F,Function.comp_apply,e.left_inv hx] using eq
  have reduce (z : ℂ) (hz : z ∈ e.target) (fix : F z = z)
      (uniq : ∀ w ∈ e.target, F w = w → w = z) :
      ∃! x : M, x ∈ e.source ∧ f x = x := by
    refine ⟨e.symm z, ⟨e.map_target hz,?_⟩,?_⟩
    · apply e.injOn (keep _ (e.map_target hz)) (e.map_target hz)
      exact fix.trans (e.right_inv hz).symm
    · rintro y ⟨hy,fy⟩
      have eq : F (e y) = e y := by simp only [F,Function.comp_apply,e.left_inv hy,fy]
      exact (e.left_inv hy).symm.trans (congrArg e.symm (uniq (e y) (e.map_source hy) eq))
  rcases round with plane | disk
  · have all (z : ℂ) : z ∈ e.target := by rw [plane]; exact mem_univ _
    have cont : Continuous F := continuous_iff_continuousAt.mpr fun z => (analytic z (all z)).continuousAt
    let E : ℂ ≃ₜ ℂ :=
      { toEquiv := ⟨F,F,fun z => invol z (all z),fun z => invol z (all z)⟩
        continuous_toFun := cont
        continuous_invFun := cont }
    obtain ⟨w,_,ne⟩ := changed
    obtain ⟨z,fix,uniq⟩ := third_axis_plane_unique_fixed_point E
      (fun z => invol z (all z)) (fun z => (analytic z (all z)).differentiableAt) ⟨w,ne⟩
    exact reduce z (all z) fix (fun w _ eq => uniq w eq)
  · obtain ⟨z, ⟨hz,fix⟩,uniq⟩ := third_axis_disk_unique_fixed_point F
      (disk ▸ maps) (disk ▸ invol) (disk ▸ analytic) (disk ▸ changed)
    exact reduce z (disk.symm ▸ hz) fix (fun w hw eq => uniq w ⟨disk ▸ hw,eq⟩)

/-- A nontrivial conformal involution preserving an open topological disk has one fixed
point in that disk. The chart is uniformized using the given Riemann surface structure. -/
theorem third_axis_invariant_disk_unique_fixed_point
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (f : M ≃ₜ M) (inv : Involutive f) (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f)
    (U : Opens M) (keep : ∀ x ∈ (U : Set M), f x ∈ (U : Set M))
    (top : Nonempty (U ≃ₜ ℂ)) (nontriv : ∃ x ∈ (U : Set M), f x ≠ x) :
    ∃! x : M, x ∈ (U : Set M) ∧ f x = x := by
  let : Nonempty U := ⟨top.some.symm 0⟩
  have finish (T : Opens ℂ) (E : Diffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) U T ω)
      (round : (T : Set ℂ) = univ ∨ (T : Set ℂ) = complexUnitDisk) :
      ∃! x : M, x ∈ (U : Set M) ∧ f x = x := by
    obtain ⟨e,src,tgt,atlas⟩ := holomorphic_subdomain_coordinate U T inferInstance E
    have hkeep : ∀ x∈e.source, f x∈e.source := by simpa only [src] using keep
    have hround : e.target=univ ∨ e.target=complexUnitDisk := by simpa only [tgt] using round
    have hne : ∃ x ∈ e.source, f x ≠ x := src ▸ nontriv
    simpa only [src] using third_axis_fixed_in_round_chart f inv hol e atlas hkeep hne hround
  rcases topological_plane_uniformization_proved U top with plane|disk
  · obtain ⟨E⟩ := plane
    obtain ⟨T,D,value⟩ := biholomorphic_coordinate_range E.injective E.isLocalDiffeomorph
    have all : (T:Set ℂ)=univ := by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨x,rfl⟩ := E.surjective z
      rw [← value x]
      exact (D x).2
    exact finish T D (Or.inl all)
  · obtain ⟨E⟩ := disk
    exact finish unitDiskOpen E (Or.inr rfl)

end TwoAxisHelicoid.Paper
