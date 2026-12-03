import TwoAxisHelicoid.PaperRawEndExactPhysicalConormal
import TwoAxisHelicoid.PaperCenteredEndDisks
import TwoAxisHelicoid.OneSidedDiskRigidFrame
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Function
open scoped Topology RealInnerProductSpace Manifold ContDiff
noncomputable section

/-- A common choice of oriented unit normal and physical globally defined
conjugate on the raw end, including the conormal formula for arbitrary
parameters and orthogonality in the originally supplied real atlas. -/
theorem PaperSurface.raw_end_physical_conjugate_and_spatial_normal (s:PaperSurface):
    ∃ (K:Set s.carrier) (Y R:s.carrier→Fin 3→ℝ),IsCompact K ∧
      Continuous (coordinateToEuclidean ∘ R) ∧ (∀ q,‖coordinateToEuclidean (R q)‖=1) ∧
      (∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0) ∧
      ∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀ v:ℂ,
          fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖:=by
  let K:=s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
  obtain ⟨compact,Y,R,ct,unit,orth,form⟩:=s.raw_actual_end_exact_conormal_form_with_global_normal (E:=ℂ)
  refine ⟨K,Y,R,compact,coordinateToEuclidean.continuous.comp ct,?_,?_,?_⟩
  · intro q
    have h:=disk_cartesian_inner (R q) (R q)
    rw [real_inner_self_eq_norm_sq,unit] at h
    nlinarith only [h,norm_nonneg (coordinateToEuclidean (R q))]
  · intro q v
    let e:=chartAt ℂ q
    have qs:q∈e.source:=mem_chart_source ℂ q
    have data: DifferentiableAt ℝ (s.position ∘ e.symm) (e q):=(s.regular_charts q (e q) (e.map_source qs)).1.differentiableAt (by simp)
    have o:=orth e.symm (e q) data v
    rw [e.left_inv qs] at o
    exact (disk_cartesian_inner _ _).trans o
  · intro p u off xd
    obtain ⟨yd,identity⟩:=form p u off xd
    refine ⟨yd,fun v=>⟨identity v,?_⟩⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,disk_cartesian_inner,disk_cartesian_inner,identity]
    rw [neg_dotProduct,dotProduct_neg,neg_neg,cross_dot_cross,unit,one_mul,orth p u xd v,mul_zero,sub_zero]
end
end TwoAxisHelicoid.Paper
