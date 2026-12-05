import TwoAxisHelicoid.PaperTheOppositelyOrientedSecondRawSheetHasAnActualContinuousMaterialParametrizationOverTheWholePolarStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The vectors in the multigraph's polar frame are actual orthogonal
unit space vectors; its signed normal coordinate is the geometrical
inner product. -/
theorem each_original_material_polar_frame_has_unit_physical_directions_and_exact_radial_reconstruction
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(isom:∀x y,T x ⬝ᵥ T y=x ⬝ᵥ y)(φ:ℝ) :
    let A:=coordinateToEuclidean ∘ T.symm
    let m:=A ![0,0,1]
    let d:=A ![Real.cos φ,Real.sin φ,0]
    ‖m‖=1 ∧ ‖d‖=1 ∧ inner ℝ d m=0 ∧ (∀v:E3,inner ℝ v m=T (surfaceCartesianEquiv v) 2) ∧
    ∀{x y:Fin 3→ℝ}{r h:ℝ},T (x-y)=otherHalfBandMap (r,φ,h) →
      coordinateToEuclidean x=coordinateToEuclidean y+r • d+h • m:=by
  intro A m d
  let e:Fin 3→ℝ:=![0,0,1]
  let v:Fin 3→ℝ:=![Real.cos φ,Real.sin φ,0]
  have iso(x y:Fin 3→ℝ):inner ℝ (A x) (A y)=x ⬝ᵥ y:=by
    rw [show inner ℝ (A x) (A y)=T.symm x ⬝ᵥ T.symm y from disk_cartesian_inner _ _,←isom,T.apply_symm_apply,T.apply_symm_apply]
  have vv : v ⬝ᵥ v=1:=by
    simpa [v,dotProduct,Fin.sum_univ_three,pow_two] using Real.cos_sq_add_sin_sq φ
  have ee : e ⬝ᵥ e=1:=by simp [e,dotProduct,Fin.sum_univ_three]
  have ve : v ⬝ᵥ e=0:=by simp [v,e,dotProduct,Fin.sum_univ_three]
  have unit (w:Fin 3→ℝ)(hw:w ⬝ᵥ w=1):‖A w‖=1:=by
    have sq:=iso w w
    rw [real_inner_self_eq_norm_sq,hw] at sq
    nlinarith only [sq,norm_nonneg (A w)]
  refine ⟨unit e ee,unit v vv,iso v e|>.trans ve,?_,?_⟩
  · intro u
    have eq:A (T (surfaceCartesianEquiv u))=u:=by dsimp only [A,Function.comp_apply];rw [T.symm_apply_apply,surfaceEuclidean_toCartesian]
    change inner ℝ u (A e)=_
    calc _=inner ℝ (A (T (surfaceCartesianEquiv u))) (A e):=congrArg (fun x=>inner ℝ x (A e)) eq.symm
         _=T (surfaceCartesianEquiv u) ⬝ᵥ e:=iso _ _
         _=_:=by simp [e,dotProduct,Fin.sum_univ_three]
  · intro x y r h val
    have coeff:otherHalfBandMap (r,φ,h)=r • v+h • e:=by
      ext i;fin_cases i <;> simp [otherHalfBandMap,v,e]
    have q:T.symm (r • v+h • e)=x-y:=by rw [←coeff,←val,T.symm_apply_apply]
    have linear:=congrArg coordinateToEuclidean q
    rw [map_sub,map_add,map_smul,map_smul,map_add,map_smul,map_smul] at linear
    change r • d+h • m=coordinateToEuclidean x-coordinateToEuclidean y at linear
    calc _=r • d+h • m+coordinateToEuclidean y:=sub_eq_iff_eq_add.mp linear.symm
         _=_:=by abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_original_material_polar_frame_has_unit_physical_directions_and_exact_radial_reconstruction

