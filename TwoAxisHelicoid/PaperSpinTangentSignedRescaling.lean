import TwoAxisHelicoid.PaperSpinCircleTangentDescent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle CategoryTheory Complex
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
def spinComplexScaleTangent (a : ℂ) (ha : a≠0) (v : SurfaceNonzeroTangent Y) : SurfaceNonzeroTangent Y :=
  ⟨⟨v.1.1,a • v.1.2⟩,smul_ne_zero ha v.2⟩

theorem continuous_spinComplexScaleTangent {X : Type} [TopologicalSpace X] (a : X → ℂ) (ha : Continuous a)
    (nz : ∀ x,a x≠0) (v : X → SurfaceNonzeroTangent Y) (hv : Continuous v) :
    Continuous (fun x=>spinComplexScaleTangent (a x) (nz x) (v x)) := by
  let w := fun x=> (v x).1
  have cw : Continuous w := continuous_subtype_val.comp hv
  let b := fun x => (w x).1
  have cb : Continuous b := (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℂ))).comp cw
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro x
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) (b x)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨cb.continuousAt,?_⟩
  have ev : ∀ᶠ z in 𝓝 x,b z∈e.baseSet := cb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..))
  have c := ((FiberBundle.continuousAt_totalSpace ℂ _).mp (cw.continuousAt (x:=x))).2
  have hs := ha.continuousAt.smul c
  apply hs.congr_of_eventuallyEq
  filter_upwards [ev] with z hz
  change (e ⟨b z,a z • (w z).2⟩).2=a z • (e (w z)).2
  rw [e.apply_eq_prod_continuousLinearEquivAt ℂ (b z) hz,e.apply_eq_prod_continuousLinearEquivAt ℂ (b z) hz]
  exact map_smul _ _ _

theorem spin_nonzero_variable_tangent_scaling (f g:C(OrientationCircle,SurfaceNonzeroTangent Y))
    (a:C(OrientationCircle,ℝ)) (nz:∀x,a x≠0) (rel:∀x,g x=scaleNonzeroTangent (a x) (nz x) (f x)) :
    geometricCircleHomologyClass g=geometricCircleHomologyClass f := by
  let b (p:unitInterval × OrientationCircle):ℂ:=((1-p.1.val)+p.1.val*(a p.2):ℝ)+(p.1.val*(1-p.1.val):ℝ)*I
  have cb:Continuous b := by unfold b;fun_prop
  have bn (p:unitInterval × OrientationCircle):b p≠0 := by
    intro e
    have imag:=congrArg Complex.im e
    have realPart:=congrArg Complex.re e
    simp [b] at imag realPart
    rcases imag with zero|one
    · simp [zero] at realPart
    · have eq:p.1.val=1 := by linarith
      exact nz p.2 (by simpa [eq] using realPart)
  let H:ContinuousMap.Homotopy f g:={
    toFun:=fun p=>spinComplexScaleTangent (b p) (bn p) (f p.2)
    continuous_toFun:=continuous_spinComplexScaleTangent b cb bn _ (f.continuous.comp continuous_snd)
    map_zero_left:=fun x=>by apply Subtype.ext;change (⟨(f x).1.1,b (0,x) • (f x).1.2⟩:TangentBundle 𝓘(ℂ) Y)=(f x).1;simp [b]
    map_one_left:=fun x=>by rw [rel];apply Subtype.ext;change (⟨(f x).1.1,b (1,x) • (f x).1.2⟩:TangentBundle 𝓘(ℂ) Y)=⟨(f x).1.1,(a x:ℂ) • (f x).1.2⟩;simp [b] }
  have same:geometricSingularH1Map f=geometricSingularH1Map g :=
    (show TopCat.Homotopy (TopCat.ofHom _) (TopCat.ofHom _) from H).congr_homologyMap_singularChainComplexFunctor spinCoefficient 1
  let i:=ContinuousMap.id OrientationCircle
  exact (geometricCircleHomologyClass_map g i).symm.trans ((congrArg (fun k:geometricSingularH1 OrientationCircle ⟶ geometricSingularH1 (SurfaceNonzeroTangent Y)=> k (geometricCircleHomologyClass i)) same.symm).trans (geometricCircleHomologyClass_map f i))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_nonzero_variable_tangent_scaling
