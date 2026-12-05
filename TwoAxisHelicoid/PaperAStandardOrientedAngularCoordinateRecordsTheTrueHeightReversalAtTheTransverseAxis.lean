import TwoAxisHelicoid.PaperNoClosedOriginalEndLiftCanMakeANonzeroTurnAroundItsPhysicalStraightAxis
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.RegularGraphCoordinates
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
/-- With either physical axis m, choose complex horizontal coordinates
sending the other true straight line to the real axis. Its actual Schwarz
half turn acts by complex conjugation and fixes any zero-height point
with real projection. -/
theorem both_standard_genuine_axes_admit_an_angular_coordinate_reversing_true_height_under_transverse_reflection
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position){m:E3}(axis:m=e1 ∨ m=e3):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(u:E3)(P:E3→L[ℝ]ℂ)(J:ℂ→E3)(F:s.carrier≃ₜs.carrier),
      ((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧ (∀q,inner ℝ m (X (F q))= -inner ℝ m (X q)) ∧ (∀t:ℝ,t • u∈s.image) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      (∀v:E3,P (fixedNormalProjection m v)=P v) ∧ J 1=u ∧ (∀z:ℂ,P (J z)=z) ∧
      (∀z:ℂ,inner ℝ m (J z)=0) ∧ (∀z:ℂ,‖J z‖=‖z‖) ∧ Continuous J ∧
      (∀q,P (X (F q))=star (P (X q))) ∧
      ∀q,inner ℝ m (X q)=0→(P (X q)).im=0→F q=q:=by
  intro X
  obtain ⟨f,g,_,_,fx,gz,_,_,_⟩:=paper_two_axis_curvature_halfTurn_invariance s horizontal vertical
  rcases axis with rfl|rfl
  · let P:E3→L[ℝ]ℂ:=(spatialGraphProjection 2 1).comp surfaceCartesianEquiv.toContinuousLinearMap
    let J:ℂ→E3:=fun z=>z.re • e3+z.im • e2
    have h(v:E3):inner ℝ e1 v=v 0:=by simp [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three]
    have coord(v:E3):P v=⟨v 2,v 1⟩:=rfl
    have jr(z:ℂ):P (J z)=z:=by apply Complex.ext <;> simp [coord,J,e3,e2]
    have innerJ(z:ℂ):inner ℝ e1 (J z)=0:=by simp [h,J,e3,e2]
    have size(z:ℂ):‖J z‖=‖z‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [←real_inner_self_eq_norm_sq,inner_eq_dot,Complex.sq_norm]
      simp [J,e3,e2,dotProduct,Fin.sum_univ_three,Complex.normSq_apply,add_comm]
    refine ⟨e3,P,J,g,Or.inl ⟨rfl,rfl⟩,?_,?_,?_,?_,?_,jr,innerJ,size,?_,?_,?_⟩
    · intro q
      rw [h,h]
      change s.position (g q) 0= -s.position q 0
      rw [gz];rfl
    · intro t
      obtain ⟨p,eq⟩:=vertical t
      refine ⟨p,?_⟩
      change coordinateToEuclidean (s.position p)=_
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e3]
    · intro z
      constructor
      · intro eq
        have a:=congrArg Complex.re eq
        have b:=congrArg Complex.im eq
        change z 2=0 at a
        change z 1=0 at b
        refine ⟨z 0,?_⟩
        apply PiLp.ext;intro k;fin_cases k <;> simp [e1,a,b]
      · rintro ⟨t,rfl⟩
        apply Complex.ext <;> simp [coord,e1]
    · intro x
      rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show P e1=0 from by apply Complex.ext <;> norm_num [coord,e1],smul_zero,sub_zero]
    · simp [J]
    · fun_prop (disch:=assumption)
    · intro q
      change P (coordinateToEuclidean (s.position (g q)))=star (P (coordinateToEuclidean (s.position q)))
      rw [gz]
      apply Complex.ext <;> rfl
    · intro q h0 re
      apply s.closedEmbedding.injective
      rw [gz]
      rw [h] at h0
      change s.position q 0=0 at h0
      change s.position q 1=0 at re
      ext k
      fin_cases k <;> simp [halfTurnZ,h0,re]
  · let P:E3→L[ℝ]ℂ:=(spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap
    let J:ℂ→E3:=fun z=>z.re • e1+z.im • e2
    have h(v:E3):inner ℝ e3 v=v 2:=by simp [inner_eq_dot,e3,dotProduct,Fin.sum_univ_three]
    have coord(v:E3):P v=⟨v 0,v 1⟩:=rfl
    have jr(z:ℂ):P (J z)=z:=by apply Complex.ext <;> simp [coord,J,e1,e2]
    have innerJ(z:ℂ):inner ℝ e3 (J z)=0:=by simp [h,J,e1,e2]
    have size(z:ℂ):‖J z‖=‖z‖:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [←real_inner_self_eq_norm_sq,inner_eq_dot,Complex.sq_norm]
      simp [J,e1,e2,dotProduct,Fin.sum_univ_three,Complex.normSq_apply]
    refine ⟨e1,P,J,f,Or.inr ⟨rfl,rfl⟩,?_,?_,?_,?_,?_,jr,innerJ,size,?_,?_,?_⟩
    · intro q
      rw [h,h]
      change s.position (f q) 2= -s.position q 2
      rw [fx];rfl
    · intro t
      obtain ⟨p,eq⟩:=horizontal t
      refine ⟨p,?_⟩
      change coordinateToEuclidean (s.position p)=_
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e1]
    · intro z
      constructor
      · intro eq
        have a:=congrArg Complex.re eq
        have b:=congrArg Complex.im eq
        change z 0=0 at a
        change z 1=0 at b
        refine ⟨z 2,?_⟩
        apply PiLp.ext;intro k;fin_cases k <;> simp [e3,a,b]
      · rintro ⟨t,rfl⟩
        apply Complex.ext <;> simp [coord,e3]
    · intro x
      rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show P e3=0 from by apply Complex.ext <;> norm_num [coord,e3],smul_zero,sub_zero]
    · simp [J]
    · fun_prop (disch:=assumption)
    · intro q
      change P (coordinateToEuclidean (s.position (f q)))=star (P (coordinateToEuclidean (s.position q)))
      rw [fx]
      apply Complex.ext <;> rfl
    · intro q h0 re
      apply s.closedEmbedding.injective
      rw [fx]
      rw [h] at h0
      change s.position q 2=0 at h0
      change s.position q 1=0 at re
      ext k
      fin_cases k <;> simp [halfTurnX,h0,re]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_standard_genuine_axes_admit_an_angular_coordinate_reversing_true_height_under_transverse_reflection
