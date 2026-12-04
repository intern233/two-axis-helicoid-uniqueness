import TwoAxisHelicoid.PaperCubicalZero

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology

/-- Continuous curves meet continuous squares under strict signs on the
six faces in any faithful Cartesian coordinates. Neither map needs to be
injective, differentiable, or transverse. -/
theorem continuous_square_arc_intersection {E:Type*} [TopologicalSpace E] (T:E→Fin 3→ℝ)
    (ct:Continuous T) (inj:Injective T) (D:unitInterval×unitInterval→E) (γ:unitInterval→E)
    (cd:Continuous D) (cg:Continuous γ)
    (left:∀s t,T (D (0,s)) 0<T (γ t) 0) (right:∀s t,T (γ t) 0<T (D (1,s)) 0)
    (front:∀s t,T (D (s,0)) 1<T (γ t) 1) (back:∀s t,T (γ t) 1<T (D (s,1)) 1)
    (below:∀p,T (γ 0) 2<T (D p) 2) (above:∀p,T (D p) 2<T (γ 1) 2):
    ∃p t,D p=γ t:=by
  let d:=fun x:Fin 3→unitInterval=>T (D (x 0,x 1))
  let g:=fun x:Fin 3→unitInterval=>T (γ (x 2))
  have dc:Continuous d:=(ct.comp cd).comp ((continuous_apply 0).prodMk (continuous_apply 1))
  have gc:Continuous g:=(ct.comp cg).comp (continuous_apply 2)
  let f:=fun x:Fin 3→unitInterval=>![d x 0-g x 0,d x 1-g x 1,g x 2-d x 2]
  have fc:Continuous f:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_apply 0).comp dc).sub ((continuous_apply 0).comp gc)
    · exact ((continuous_apply 1).comp dc).sub ((continuous_apply 1).comp gc)
    · exact ((continuous_apply 2).comp gc).sub ((continuous_apply 2).comp dc)
  have low (x:Fin 3→unitInterval) (i:Fin 3) (h:x i=0):f x i<0:=by
    fin_cases i
    · apply sub_neg.mpr
      change T (D (x 0,x 1)) 0<T (γ (x 2)) 0
      rw [show x 0=0 from h]
      exact left _ _
    · apply sub_neg.mpr
      change T (D (x 0,x 1)) 1<T (γ (x 2)) 1
      rw [show x 1=0 from h]
      exact front _ _
    · apply sub_neg.mpr
      change T (γ (x 2)) 2<T (D (x 0,x 1)) 2
      rw [show x 2=0 from h]
      exact below _
  have high (x:Fin 3→unitInterval) (i:Fin 3) (h:x i=1):0<f x i:=by
    fin_cases i
    · apply sub_pos.mpr
      change T (γ (x 2)) 0<T (D (x 0,x 1)) 0
      rw [show x 0=1 from h]
      exact right _ _
    · apply sub_pos.mpr
      change T (γ (x 2)) 1<T (D (x 0,x 1)) 1
      rw [show x 1=1 from h]
      exact back _ _
    · apply sub_pos.mpr
      change T (D (x 0,x 1)) 2<T (γ (x 2)) 2
      rw [show x 2=1 from h]
      exact above _
  obtain ⟨x,eq⟩:=Cubical.continuous_cube_opposite_faces_zero f fc low high
  refine ⟨(x 0,x 1),x 2,inj (funext (fun i=>?_))⟩
  fin_cases i
  · exact sub_eq_zero.mp (congrFun eq 0)
  · exact sub_eq_zero.mp (congrFun eq 1)
  · exact (sub_eq_zero.mp (congrFun eq 2)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_square_arc_intersection

