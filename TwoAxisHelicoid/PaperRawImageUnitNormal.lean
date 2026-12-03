import TwoAxisHelicoid.PuncturedMinimalUnitNormal
import TwoAxisHelicoid.PaperGeometricInducedAtlas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Orientability of the topological punctured torus supplies an actual
geometric unit normal on its embedded image, tested against every ambient
differentiable parameter taking values locally in the surface. -/
theorem raw_punctured_torus_has_geometric_unit_normal {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) : ∃ N, IsGeometricUnitNormalField M N := by
  classical
  obtain ⟨s,rfl⟩ := hM
  obtain ⟨n,cn,un,orth⟩ := punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ s.image := emb.toHomeomorph
  let N := fun x : E3 => if h : x∈s.image then n (j.symm ⟨x,h⟩) else 0
  have value (x : s.image) : N x = n (j.symm x) := by simp [N,x.property]
  have pos (x : s.image) : s.position (j.symm x) = WithLp.ofLp (x:E3) :=
    congrArg (fun q : s.image => WithLp.ofLp (q:E3)) (j.apply_symm_apply x)
  refine ⟨N,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (cn.comp j.symm.continuous).congr fun x => (value x).symm
  · intro x hx
    rw [value ⟨x,hx⟩]
    exact un _
  · intro X z D hd inside v
    let q : s.image := ⟨X z,inside.self_of_nhds⟩
    let lift := fun w : ℂ => j.symm (if h : X w∈s.image then ⟨X w,h⟩ else q)
    have hq : lift z = j.symm q := by simp [lift,inside.self_of_nhds,q]
    have equal : s.position ∘ lift =ᶠ[𝓝 z] surfaceCartesianEquiv ∘ X := by
      filter_upwards [inside] with w hw
      simp only [Function.comp_apply,lift,dite_eq_left hw]
      exact (pos ⟨X w,hw⟩).trans (by rfl)
    have d := (surfaceCartesianEquiv.hasFDerivAt.comp z hd).congr_of_eventuallyEq equal
    have reg := smooth_surface_regular_manifold_chart s.smooth s.immersion
    obtain ⟨J,_,factor⟩ := embedded_surface_parameter_chart_derivative s.closedEmbedding.isEmbedding
      (reg (lift z)) (mem_chart_source ℂ (lift z)) d
    have fv := congrArg (fun T : ℂ →L[ℝ] (Fin 3 → ℝ) => T v) factor
    have perp := orth (lift z) (J v)
    change fderiv ℝ (s.position ∘ (chartAt ℂ (lift z)).symm) ((chartAt ℂ (lift z)) (lift z)) (J v) =
      surfaceCartesianEquiv (D v) at fv
    rw [fv,surfaceEuclidean_toCartesian,hq] at perp
    change ⟪D v,N q⟫ = 0
    rw [value]
    exact perp

end TwoAxisHelicoid.Paper
