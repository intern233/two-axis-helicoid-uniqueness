import TwoAxisHelicoid.PaperGeometricNormalCross
import TwoAxisHelicoid.MinimalManifoldComplexStructure

/-! An arbitrary ordinary properly embedded minimal punctured torus,
with a given geometric unit normal, carries the genuine induced complex
atlas of Definition 2.4. No axes, end, or curvature premise is used. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Matrix InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 2400000

/-- Convert actual oriented isothermal coordinates into the frozen paper predicate. -/
theorem paper_oriented_chart_is_induced {M:Set E3} {N:E3 → E3}
    (normal:IsGeometricUnitNormalField M N)
    {d:OpenPartialHomeomorph M ℂ}
    (iso:OrientedIsothermalChart (fun x:M=>WithLp.ofLp (x:E3))
      (fun x:M=>WithLp.ofLp (N x)) d) {z:ℂ} (hz:z∈d.target) :
    ∃ D:ℂ →L[ℝ] E3,HasFDerivAt (fun w=>(d.symm w:E3)) D z ∧
      D 1≠0 ∧ ⟪D 1,D I⟫=0 ∧ ‖D 1‖=‖D I‖ ∧
      ∃ c:ℝ,0<c ∧ cross3 (D 1) (D I)=c • N (d.symm z) := by
  let X:=((fun x:M=>WithLp.ofLp (x:E3))∘d.symm)
  let L:=fderiv ℝ X z
  let D:=coordinateToEuclidean.comp L
  have hd:HasFDerivAt (fun w=>(d.symm w:E3)) D z:=
    coordinateToEuclidean.hasFDerivAt.comp z ((iso.1 z hz).1.differentiableAt (by simp)).hasFDerivAt
  have inj:Function.Injective D:=surfaceCartesianEquiv.symm.injective.comp (iso.1 z hz).2
  have perp:=normal.perpendicular _ z D hd (Eventually.of_forall fun w=>(d.symm w).property)
  obtain ⟨c,hc,cross⟩:=paper_injective_normal_cross D inj (normal.unit _ (d.symm z).property) perp
  obtain ⟨⟨a,ha,metric⟩,orient⟩:=iso.2 z hz
  have met:=conformal_immersion_of_metric_factor L ha metric
  have h1:D 1≠0:=by
    intro h
    exact one_ne_zero (inj (h.trans D.map_zero.symm))
  have orth:⟪D 1,D I⟫=0:=by rw [inner_eq_dot];exact met.2.1
  have equal:‖D 1‖=‖D I‖:=by
    have h:‖D 1‖^2=‖D I‖^2:=by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot]
      exact met.1
    nlinarith [norm_nonneg (D 1),norm_nonneg (D I)]
  have positive:0<c:=by
    have h:0<⟪cross3 (D 1) (D I),N (d.symm z)⟫:=by
      rw [inner_eq_dot]
      exact orient
    rw [cross,real_inner_smul_left,real_inner_self_eq_norm_sq,
      normal.unit _ (d.symm z).property,one_pow,mul_one] at h
    exact h
  exact ⟨D,hd,h1,orth,equal,c,positive,cross⟩

/-- No prescribed conformal atlas is part of the surface hypothesis. -/
theorem geometric_unit_normal_has_induced_atlas {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    (normal:IsGeometricUnitNormalField M N) :
    ∃ S:ChartedSpace ℂ M,IsComplexStructureOf M N S := by
  obtain ⟨s,hs⟩:=hM
  have emb:IsEmbedding (coordinateToEuclidean∘s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier ≃ₜ M:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  let F:M → Fin 3 → ℝ:=fun x=>WithLp.ofLp (x:E3)
  let n:M → Fin 3 → ℝ:=fun x=>WithLp.ofLp (N x)
  have nc:Continuous n:=surfaceCartesianEquiv.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp normal.continuous)
  have reg:=smooth_surface_regular_manifold_chart s.smooth s.immersion
  have cover:∀ x:M,∃ e:OpenPartialHomeomorph M ℂ,x∈e.source ∧
      ContDiffAt ℝ 2 (F∘e.symm) (e x) ∧ Function.Injective (fderiv ℝ (F∘e.symm) (e x)) ∧
      (∀ᶠ y in 𝓝 (e x),coordinateMeanCurvature (F∘e.symm) y=0) ∧
      surfaceTangentCross (F∘e.symm) (e x) ⬝ᵥ n x≠0 := by
    intro x
    let c:=chartAt ℂ (j.symm x)
    let e:=j.symm.toOpenPartialHomeomorph.trans c
    have hx:x∈e.source:=⟨mem_univ x,mem_chart_source ℂ (j.symm x)⟩
    have hz:e x∈c.target:=c.map_source (mem_chart_source ℂ (j.symm x))
    have position:F∘e.symm=s.position∘c.symm:=rfl
    have hr:=reg (j.symm x) (e x) hz
    refine ⟨e,hx,?_,?_,?_,?_⟩
    · rw [position];exact hr.1.of_le (by norm_num)
    · rw [position];exact hr.2
    · rw [position]
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact minimal_surface_chart_meanCurvature_zero reg s.minimal (reg (j.symm x)) hy
    · let L:=fderiv ℝ (F∘e.symm) (e x)
      let D:=coordinateToEuclidean.comp L
      have regL:Function.Injective L:=by simpa only [L,position] using hr.2
      have differentiable:DifferentiableAt ℝ (F∘e.symm) (e x):=by
        rw [position];exact hr.1.differentiableAt (by simp)
      have hd:HasFDerivAt (fun w=>(e.symm w:E3)) D (e x):=
        coordinateToEuclidean.hasFDerivAt.comp (e x) differentiable.hasFDerivAt
      have perp:=normal.perpendicular _ (e x) D hd
        (Eventually.of_forall fun w=>(e.symm w).property)
      have center:e.symm (e x)=x:=e.left_inv hx
      rw [center] at perp
      obtain ⟨a,ha,cross⟩:=paper_injective_normal_cross D
        (surfaceCartesianEquiv.symm.injective.comp regL) (normal.unit _ x.property) perp
      have dot:⟪cross3 (D 1) (D I),N x⟫=a:=by
        rw [cross,real_inner_smul_left,real_inner_self_eq_norm_sq,
          normal.unit _ x.property,one_pow,mul_one]
      rw [inner_eq_dot] at dot
      change surfaceTangentCross (F∘e.symm) (e x) ⬝ᵥ n x=a at dot
      rw [dot];exact ha
  obtain ⟨S,manifold,iso⟩:=minimal_surface_induced_complex_structure nc cover
  let _:=S
  exact ⟨S,manifold,fun d hd z hz=>paper_oriented_chart_is_induced normal (iso d hd) hz⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.geometric_unit_normal_has_induced_atlas
