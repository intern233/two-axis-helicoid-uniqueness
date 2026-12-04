import TwoAxisHelicoid.PaperUnconditionalSpinJetParity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Function
open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "X" => V × Module.Dual ℂ V
local notation "Q" => splitLaurentResidueForm (V:=V)

/-- Construct hyperbolic coordinates centered at any maximal isotropic
Laurent-jet plane: the original plane becomes the first summand and the
second summand is an actual isotropic dual complement. -/
theorem spinJetWittChart (F : Submodule ℂ X) (half : finrank ℂ F=finrank ℂ V)
    (orth : ∀ z,z∈F ↔ ∀ w∈F,Q z w=0) :
    ∃ W : (F × Module.Dual ℂ F) ≃ₗ[ℂ] X,
      (∀ a : F,W (a,0)=a.val) ∧
      (∀ z w,Q (W z) (W w)=z.2 w.1+w.2 z.1) := by
  let P : X →ₗ[ℂ] Module.Dual ℂ F := F.subtype.dualMap.comp Q
  have ker : LinearMap.ker P=F := by
    ext x
    constructor
    · intro hx
      apply (orth x).2
      intro y hy
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨y,hy⟩
    · intro hx
      apply LinearMap.ext
      intro y
      exact (orth x).1 hx y.val y.property
  have sur : LinearMap.range P=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have all := P.finrank_range_add_finrank_ker
    rw [ker,finrank_prod,Subspace.dual_finrank_eq,half] at all
    rw [Subspace.dual_finrank_eq,half]
    omega
  obtain ⟨j,hj⟩ := P.exists_rightInverse_of_surjective sur
  have right (a : Module.Dual ℂ F) : P (j a)=a := LinearMap.congr_fun hj a
  let B := ((LinearMap.comp Q j).compl₂ j)
  let c : Module.Dual ℂ F →ₗ[ℂ] F := ((2:ℂ)⁻¹) • (Module.evalEquiv ℂ F).symm.toLinearMap.comp B
  have value (a b : Module.Dual ℂ F) : b (c a) = (2:ℂ)⁻¹*Q (j a) (j b) := by
    change b ((2:ℂ)⁻¹ • (Module.evalEquiv ℂ F).symm (B a))=_
    rw [map_smul,Module.apply_evalEquiv_symm_apply]
    rfl
  let k := j-F.subtype.comp c
  have inside (x : F) : P x.val=0 := LinearMap.mem_ker.mp (ker.symm ▸ x.property)
  have rk (a : Module.Dual ℂ F) : P (k a)=a := by
    change P (j a-(c a).val)=_
    rw [map_sub,right,inside,sub_zero]
  have pair (a : Module.Dual ℂ F) (x : F) : Q (j a) x.val = a x := LinearMap.congr_fun (right a) x
  have sym (s t : X) : Q s t=Q t s := add_comm _ _
  have iso (a b : Module.Dual ℂ F) : Q (k a) (k b)=0 := by
    change Q (j a-(c a).val) (j b-(c b).val)=0
    simp only [map_sub,LinearMap.sub_apply]
    rw [pair,sym (c a).val (j b),pair,
      (orth (c a).val).1 (c a).property (c b).val (c b).property,value,value,sym (j b) (j a)]
    ring
  let W : (F × Module.Dual ℂ F) →ₗ[ℂ] X := F.subtype.coprod k
  have val (z : F × Module.Dual ℂ F) : W z=z.1.val+k z.2 := rfl
  have coord (z : F × Module.Dual ℂ F) : P (W z)=z.2 := by rw [val,map_add,inside,rk,zero_add]
  have inj : Injective W := by
    intro x y eq
    have cov := (coord x).symm.trans ((congrArg P eq).trans (coord y))
    apply Prod.ext _ cov
    have inf := eq
    rw [val,val,cov] at inf
    exact Subtype.ext (add_right_cancel inf)
  have onto : Surjective W := by
    intro x
    let a := P x
    have hk : x-k a∈LinearMap.ker P := by change P (x-k a)=0; rw [map_sub,rk]; exact sub_self _
    have kf : x-k a∈F := Eq.mp (congrArg (fun S : Submodule ℂ X => x-k a∈S) ker) hk
    exact ⟨(⟨x-k a,kf⟩,a),sub_add_cancel x (k a)⟩
  refine ⟨LinearEquiv.ofBijective W ⟨inj,onto⟩,?_,?_⟩
  · intro x
    change x.val+k 0=x.val
    rw [map_zero,add_zero]
  · intro x y
    change Q (W x) (W y)=_
    have eval (a : Module.Dual ℂ F) (b : F) : Q (k a) b.val=a b := LinearMap.congr_fun (rk a) b
    rw [val,val]
    simp only [map_add,LinearMap.add_apply]
    rw [(orth _).1 x.1.property y.1.val y.1.property,
      iso,eval,sym _ (k y.2),eval]
    abel

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinJetWittChart
