import TwoAxisHelicoid.AntiholomorphicInvolutionFixedPoint
import TwoAxisHelicoid.HolomorphicSubdomainCoordinate
import TwoAxisHelicoid.ProvedPlaneUniformization
import TwoAxisHelicoid.OriginalSurfaceSchwarz

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function TopologicalSpace
open scoped Topology ContDiff Manifold ComplexConjugate

private theorem antiholomorphic_round_chart_involution_fixed_point
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (f : M ≃ₜ M) (inv : Involutive f) (anti : AntiholomorphicInSurfaceCharts f)
    (e : OpenPartialHomeomorph M ℂ)
    (atlas : e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (keep : ∀ x∈e.source, f x∈e.source)
    (round : e.target=univ ∨ e.target=complexUnitDisk) :
    ∃ x∈e.source, f x=x := by
  let F := e ∘ f ∘ e.symm
  have maps : MapsTo F e.target e.target := fun z hz =>
    e.map_source (keep _ (e.map_target hz))
  have invol (z : ℂ) (hz : z∈e.target) : F (F z)=z := by
    dsimp only [F,Function.comp_apply]
    rw [e.left_inv (keep _ (e.map_target hz)),inv,e.right_inv hz]
  have antih (z : ℂ) (hz : conj z∈e.target) : AnalyticAt ℂ (F ∘ conj) z := by
    have h := anti e e atlas atlas (e.symm (conj z)) (e.map_target hz)
      (keep _ (e.map_target hz))
    simpa only [F,Function.comp_def,e.right_inv hz,starRingEnd_self_apply] using h
  have pull (z : ℂ) (hz : z∈e.target) (fix : F z=z) :
      ∃ x∈e.source, f x=x := by
    refine ⟨e.symm z,e.map_target hz,?_⟩
    have eq := congrArg e.symm fix
    change e.symm (e (f (e.symm z)))=e.symm z at eq
    rwa [e.left_inv (keep _ (e.map_target hz))] at eq
  rcases round with plane|disk
  · have target (z : ℂ) : z∈e.target := by rw [plane]; exact mem_univ z
    have continuous : Continuous F := continuous_iff_continuousAt.mpr fun z =>
      (e.continuousAt (keep _ (e.map_target (target z)))).comp (f := f ∘ e.symm)
        (f.continuous.continuousAt.comp (f := e.symm) (e.symm.continuousAt (target z)))
    let E : ℂ ≃ₜ ℂ :=
      { toEquiv := ⟨F,F,fun z => invol z (target z),fun z => invol z (target z)⟩
        continuous_toFun := continuous
        continuous_invFun := continuous }
    obtain ⟨z,hz⟩ := antiholomorphic_plane_involution_fixed_point E
      (fun z => invol z (target z)) (fun z => antih z (target (conj z)))
    exact pull z (target z) hz
  · have maps' : MapsTo F complexUnitDisk complexUnitDisk := disk ▸ maps
    have inv' : ∀ z∈complexUnitDisk, F (F z)=z := disk ▸ invol
    have anti' : AnalyticOnNhd ℂ (F ∘ conj) complexUnitDisk := by
      intro z hz
      apply antih
      rw [disk]
      simpa using hz
    obtain ⟨z,hz,fix⟩ := antiholomorphic_disk_involution_fixed_point F maps' inv' anti'
    exact pull z (disk.symm ▸ hz) fix

/-- An invariant open topological disk in a Riemann surface contains
a fixed point of every antiholomorphic involution preserving it. The
actual complex atlas is uniformized; a topological disk marking is not
silently treated as holomorphic. -/
theorem antiholomorphic_open_plane_involution_fixed_point
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (f : M ≃ₜ M) (inv : Involutive f) (anti : AntiholomorphicInSurfaceCharts f)
    (U : Opens M) (keep : ∀ x∈(U:Set M), f x∈(U:Set M))
    (top : Nonempty (U ≃ₜ ℂ)) :
    ∃ x∈(U:Set M), f x=x := by
  let : Nonempty U := ⟨top.some.symm 0⟩
  have finish (T : Opens ℂ) (E : Diffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) U T ω)
      (round : (T:Set ℂ)=univ ∨ (T:Set ℂ)=complexUnitDisk) :
      ∃ x∈(U:Set M), f x=x := by
    obtain ⟨e,src,tgt,atlas⟩ := holomorphic_subdomain_coordinate U T inferInstance E
    have hkeep : ∀ x∈e.source, f x∈e.source := by simpa only [src] using keep
    have hround : e.target=univ ∨ e.target=complexUnitDisk := by simpa only [tgt] using round
    simpa only [src] using antiholomorphic_round_chart_involution_fixed_point f inv anti e atlas hkeep hround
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

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.antiholomorphic_open_plane_involution_fixed_point
