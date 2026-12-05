import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric InnerProductSpace Filter Topology
open Matrix
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

theorem the_actual_ambient_geometric_normal_can_be_chosen_to_agree_with_the_specified_raw_material_normal
    (s:PaperSurface) (n:s.carrier→E3) (cn:Continuous n) (un:∀q,‖n q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (n q)=0) :
    ∃ N:E3→E3,IsGeometricUnitNormalField s.image N ∧ ∀q:s.carrier,N (coordinateToEuclidean (s.position q))=n q := by
  classical
  have emb : IsEmbedding (coordinateToEuclidean ∘ s.position) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j : s.carrier ≃ₜ s.image := emb.toHomeomorph
  let N := fun x : E3 => if h : x∈s.image then n (j.symm ⟨x,h⟩) else 0
  have value (x : s.image) : N x = n (j.symm x) := by simp [N,x.property]
  have pos (x : s.image) : s.position (j.symm x) = WithLp.ofLp (x:E3) :=
    congrArg (fun q : s.image => WithLp.ofLp (q:E3)) (j.apply_symm_apply x)
  refine ⟨N,⟨?_,?_,?_⟩,?_⟩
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
  · intro p
    change N (j p).1=n p
    exact (value (j p)).trans (congrArg n (j.symm_apply_apply p))

theorem an_arbitrary_original_surface_has_an_actual_end_conjugate_with_a_single_ambient_geometric_normal_for_all_material_parameters
    (s:PaperSurface) :
    ∃(K:Set s.carrier)(Y:s.carrier→Fin 3→ℝ)(N:E3→E3),IsCompact K ∧ IsGeometricUnitNormalField s.image N ∧
      ∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
          fderiv ℝ (Y ∘ p) u v= -(surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖ := by
  obtain ⟨K,Y,R,kc,cn,unit,ortho,deriv⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨N,normal,value⟩:=the_actual_ambient_geometric_normal_can_be_chosen_to_agree_with_the_specified_raw_material_normal s (coordinateToEuclidean ∘ R) cn unit ortho
  refine ⟨K,Y,N,kc,normal,?_⟩
  intro p u outside dx
  obtain ⟨dy,all⟩:=deriv p u outside dx
  refine ⟨dy,?_⟩;intro v
  rw [value]
  exact all v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_arbitrary_original_surface_has_an_actual_end_conjugate_with_a_single_ambient_geometric_normal_for_all_material_parameters

