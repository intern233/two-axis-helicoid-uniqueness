import TwoAxisHelicoid.PaperSpinBranchVelocityIndex
import TwoAxisHelicoid.PaperHyperellipticOriginalDimension
import TwoAxisHelicoid.PaperEmbeddedCurveTurning

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology OnePoint BigOperators Manifold ContDiff

namespace SpinClosedScalarLoops
/-- Even winding is exactly the condition that a complex nonvanishing
scalar has a genuine closed continuous complex square root, including
its positive radial factor. -/
theorem square_root_iff (f : W) : Even (wind f) ↔ ∃ y : W,y*y=f := by
  constructor
  · intro even
    obtain ⟨u,rootLaw,closed⟩ := (circleLoopWinding_even_iff_square_lift (direction f) (direction_closed f)).mp even
    let v : C(unitInterval,ℂ) := ⟨fun t=>(Real.sqrt ‖f.val t‖:ℂ)*(u t:ℂ),
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.val.continuous.norm)).mul (continuous_subtype_val.comp u.continuous)⟩
    have nz (t) : v t≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr (f.property.1 t))).ne') (Circle.coe_ne_zero _)
    have per : v 1=v 0 := by
      change (Real.sqrt ‖f.val 1‖:ℂ)*(u 1:ℂ)=(Real.sqrt ‖f.val 0‖:ℂ)*(u 0:ℂ)
      rw [f.property.2,closed]
    refine ⟨⟨v,nz,per⟩,Subtype.ext (ContinuousMap.ext fun t=>?_)⟩
    have root := congrArg ((↑):Circle→ℂ) (rootLaw t)
    change (u t:ℂ)^2=f.val t/(‖f.val t‖:ℂ) at root
    change ((Real.sqrt ‖f.val t‖:ℂ)*(u t:ℂ))*((Real.sqrt ‖f.val t‖:ℂ)*(u t:ℂ))=f.val t
    rw [←pow_two, mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (norm_nonneg _),root]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (f.property.1 t))]
  · rintro ⟨y,hy⟩
    exact ⟨wind y,by rw [←hy,wind_mul]⟩

end SpinClosedScalarLoops
namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

def branchFactor (x : C(unitInterval,ℂ)) (away : ∀ t,x t∉B.S) (per : x 1=x 0) (e : B.S) : SpinClosedScalarLoops.W :=
  ⟨x-ContinuousMap.const _ (e:ℂ),fun t=>show x t-(e:ℂ)≠0 from sub_ne_zero.mpr (fun eq=>away t (eq.symm ▸ e.property)),congrArg (·-(e:ℂ)) per⟩

/-- A closed base loop avoiding the branch locus with even total index
lifts to an actual closed curve in the compact odd-degree cover. -/
theorem lift_even_base_loop (x : C(unitInterval,ℂ)) (away : ∀ t,x t∉B.S) (per : x 1=x 0)
    (even : Even (∑ e : B.S,SpinClosedScalarLoops.wind (B.branchFactor x away per e))) :
    ∃ y : SpinClosedScalarLoops.W,∃ u : C(unitInterval,B.Curve),u 1=u 0 ∧
      ∀ t,u t∉B.marks ∧ B.xy (u t)=(x t,y.val t) ∧ (y.val t)^2=spinBranchPolynomial B.S (x t) := by
  let p := ∏ e : B.S,B.branchFactor x away per e
  have idx : Even (SpinClosedScalarLoops.wind p) := by simpa only [p,SpinClosedScalarLoops.wind_prod] using even
  obtain ⟨y,sq⟩ := (SpinClosedScalarLoops.square_root_iff p).mp idx
  have eq (t) : (y.val t)^2=spinBranchPolynomial B.S (x t) := by
    have k := congrArg (fun f : SpinClosedScalarLoops.W=>f.val t) sq
    change y.val t*y.val t=(∏ e : B.S,B.branchFactor x away per e).val t at k
    rw [pow_two,k]
    simp [ContinuousMap.coe_prod,spinBranchPolynomial,branchFactor,Finset.prod_attach]
  let q : C(unitInterval,SpinAffineSheet B.S) := ⟨fun t=>⟨(x t,y.val t),eq t⟩,
    (x.continuous.prodMk y.val.continuous).subtype_mk _⟩
  let u : C(unitInterval,B.Curve) := ⟨fun t=>B.incl (q t),OnePoint.continuous_coe.comp q.continuous⟩
  refine ⟨y,u,?_,fun t=>⟨fun h=>away t ((B.belongs_marks _).mp h),rfl,eq t⟩⟩
  apply congrArg B.incl
  exact Subtype.ext (Prod.ext per y.property.2)

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinClosedScalarLoops.square_root_iff
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.lift_even_base_loop
