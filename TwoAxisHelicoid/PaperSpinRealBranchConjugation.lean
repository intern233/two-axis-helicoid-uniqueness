import TwoAxisHelicoid.PaperSpinExplicitModelsAllGenera
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Set Filter Complex Topology
open scoped Topology OnePoint ComplexConjugate
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0)

include rs

theorem branch_conj_fixed (e:ℂ) (he:e∈B.S) : conj e=e := by
  apply Complex.ext <;> simp [rs e he]

theorem conjugate_polynomial (x:ℂ) :
    spinBranchPolynomial B.S (conj x)=conj (spinBranchPolynomial B.S x) := by
  simp only [spinBranchPolynomial,map_prod,map_sub]
  exact Finset.prod_congr rfl (fun e he=>by rw [B.branch_conj_fixed rs e he])

theorem conjugate_reciprocal (x:ℂ) :
    spinBranchReciprocal B.S (conj x)=conj (spinBranchReciprocal B.S x) := by
  simp only [spinBranchReciprocal,map_prod,map_sub,map_mul,map_one]
  exact Finset.prod_congr rfl (fun e he=>by rw [B.branch_conj_fixed rs e he])

def conjugateAffinePoint (q:SpinAffineSheet B.S) : SpinAffineSheet B.S :=
  ⟨(conj q.1.1,conj q.1.2),by
    change (conj q.1.2)^2=spinBranchPolynomial B.S (conj q.1.1)
    rw [B.conjugate_polynomial rs,←map_pow]
    exact congrArg (fun z:ℂ=>conj z) q.2⟩

omit rs in
private theorem affine_ext {u v:SpinAffineSheet B.S} (x:u.1.1=v.1.1) (y:u.1.2=v.1.2):u=v:=Subtype.ext (Prod.ext x y)

def conjugateAffine : SpinAffineSheet B.S ≃ₜ SpinAffineSheet B.S where
  toFun:=B.conjugateAffinePoint rs
  invFun:=B.conjugateAffinePoint rs
  left_inv q:=affine_ext B (Complex.conj_conj q.1.1) (Complex.conj_conj q.1.2)
  right_inv q:=affine_ext B (Complex.conj_conj q.1.1) (Complex.conj_conj q.1.2)
  continuous_toFun:=((Complex.continuous_conj.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (Complex.continuous_conj.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun:=((Complex.continuous_conj.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (Complex.continuous_conj.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

def conjugateCurve : B.Curve≃ₜB.Curve := (B.conjugateAffine rs).onePointCongr

theorem conjugate_incl (q:SpinAffineSheet B.S) : B.conjugateCurve rs (B.incl q)=B.incl (B.conjugateAffine rs q) := rfl
theorem conjugate_infinity : B.conjugateCurve rs B.infinity=B.infinity:=rfl

theorem conjugateCurve_involution (q:B.Curve) : B.conjugateCurve rs (B.conjugateCurve rs q)=q := by
  exact OnePoint.rec (C:=fun v:OnePoint (SpinAffineSheet B.S)=>B.conjugateCurve rs (B.conjugateCurve rs v)=v)
    rfl (fun v=>congrArg B.incl ((B.conjugateAffine rs).left_inv v)) q

end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.conjugateCurve
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.conjugateCurve_involution
