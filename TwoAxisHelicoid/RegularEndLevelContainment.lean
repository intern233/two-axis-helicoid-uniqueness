import TwoAxisHelicoid.HighPhysicalSuperlevels
import TwoAxisHelicoid.MinimalGraphClosedForm

namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold

/-- Physical regularity of a height value, witnessed at every point of the full level
by a differentiable Euclidean surface curve with nonzero vertical velocity. -/
def IsRegularSpatialHeightValue {M : Type*} (X : M → Fin 3 → ℝ) (c : ℝ) : Prop :=
  ∀ p : M, X p 2=c → ∃ (γ : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ),
    γ 0=X p ∧ (∀ᶠ t in 𝓝 0, γ t∈range X) ∧ HasDerivAt γ v 0 ∧ v 2≠0

theorem PaperSurface.generic_ambient_regular_height (s : PaperSurface) (F : HelicoidSpatialFrame) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ c∉D, IsRegularSpatialHeightValue (F.homeo ∘ s.position) c := by
  let X := F.homeo ∘ s.position
  let t := s.transport F
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier := s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S,mfd,harm⟩ := punctured_torus_minimal_induced_harmonic_atlas t.topologicalType t.smooth t.immersion t.minimal
  let _ : ChartedSpace ℂ s.carrier := S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := mfd
  obtain ⟨D,count,reg⟩ := @physical_height_countable_exceptional_values s.carrier s.topology s.separation S mfd _
    X t.closedEmbedding.isProperMap harm t.height_nonconstant
  refine ⟨D,count,?_⟩
  intro c hc p hp
  let d := @chartAt ℂ _ s.carrier s.topology S p
  let z := d p
  let Y := X ∘ d.symm
  have ps : p∈d.source := mem_chart_source ℂ p
  have hY : DifferentiableAt ℝ Y z := (analyticAt_pi_iff.mpr (fun i => _root_.HarmonicAt.analyticAt
    ((harm d (chart_mem_atlas ℂ p) z (d.map_source ps)).1 i))).differentiableAt
  have nz : immersionComplexCoefficient Y z 2≠0 := reg c hc p hp
  have some : ∃ v : ℂ, fderiv ℝ Y z v 2≠0 := by
    by_contra! vanish
    apply nz
    have fd : fderiv ℝ (fun w => Y w 2) z =
        (ContinuousLinearMap.proj (2:Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ Y z) :=
      ((ContinuousLinearMap.proj (2:Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z hY.hasFDerivAt).fderiv
    change (fderiv ℝ (fun w => Y w 2) z 1:ℂ)-I*(fderiv ℝ (fun w => Y w 2) z I:ℂ)=0
    rw [fd]
    change (fderiv ℝ Y z 1 2:ℂ)-I*(fderiv ℝ Y z I 2:ℂ)=0
    simp [vanish]
  obtain ⟨v,hv⟩ := some
  refine ⟨fun t => Y (z+t • v),fderiv ℝ Y z v,?_,Eventually.of_forall
    (fun t => ⟨d.symm (z+t • v),rfl⟩),graph_line_deriv hY v,hv⟩
  simp only [zero_smul,add_zero,Y,Function.comp_apply,z,d.left_inv ps]
  rfl

/-- The precise part of Bernstein--Breiner Proposition 1.7 needed here:
above a compact core the points of every regular level lie in one component
of the *full* level. Countability of exceptional values and the required
height threshold are both deduced in Lean. -/
theorem PaperSurface.upper_tail_of_regular_end_level_containment (s : PaperSurface)
    (F : HelicoidSpatialFrame) (Γ : Set s.carrier) (core : IsCompact Γᶜ)
    (one : ∀ c : ℝ, IsRegularSpatialHeightValue (F.homeo ∘ s.position) c →
      ∀ p q : (fun x : s.carrier => F.homeo (s.position x) 2) ⁻¹' {c},
        p.1∈Γ → q.1∈Γ → q∈connectedComponent p) :
    ∀ b : ℝ, ∃ U : Set s.carrier, IsPreconnected U ∧ (∀ x∈U, b<F.homeo (s.position x) 2) ∧
      ∃ b' : ℝ, ∀ x, b'<F.homeo (s.position x) 2 → x∈U := by
  let h := fun x : s.carrier => F.homeo (s.position x) 2
  have ch : Continuous h := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨D,count,regular⟩ := s.generic_ambient_regular_height F
  obtain ⟨A,bd⟩ := core.exists_bound_of_continuousOn ch.continuousOn
  apply s.upper_tail_of_unique_noncompact_regular_component F D count A
  intro c high usual p q _ _
  have inside (a : h ⁻¹' {c}) : a.1∈Γ := by
    by_contra outside
    have b : h a.1≤A := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bd _ outside)
    exact high.not_ge ((show h a.1=c from a.2) ▸ b)
  exact connectedComponent_eq (one c (regular c usual) p q (inside p) (inside q))

end TwoAxisHelicoid.Paper
