import TwoAxisHelicoid.PaperSpinMarkedBranchModel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology OnePoint ContDiff Manifold

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)
def X (p : B.Curve) := (B.xy p).1
def weight (D : Finset ℂ) (p : B.Curve) := spinBranchPolynomial D (B.X p)/(B.xy p).2
def differential (D : Finset ℂ) := spinWeightedDifferential (B.weight D) B.X

theorem differential_regular {D : Finset ℂ} (sub : D⊆B.S) (p : B.Curve) (away : p∉B.marks) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun y=>(⟨y,B.differential D y⟩ : SurfaceCotangentTotal (Y:=B.Curve))) p ∧
        (show ℂ →L[ℂ] ℂ from B.differential D p) 1≠0 := by
  classical
  obtain ⟨q,rfl⟩ : ∃ q : SpinAffineSheet B.S,B.incl q=p := by
    cases p using OnePoint.rec with
    | infty => exact False.elim (away (Finset.mem_insert_self _ _))
    | coe q => exact ⟨q,rfl⟩
  let x := q.val.1
  let y := q.val.2
  have ax : x∉B.S := fun h=>away ((B.belongs_marks q).mpr h)
  let a := spinAffineRegularChart B.S x y ax q.property
  let d := B.finiteChart a
  let u := spinBranchLocalSquareRoot B.S x y
  have hx : B.incl q∈d.source := (finiteOnePointChart_coe_source _ q).mpr (spinAffineRegularChart_center B.S q ax)
  have dc := contMDiffAt_of_mem_maximalAtlas (B.finiteChart_maximal a) hx
  have dy : ∀ᶠ z in 𝓝 (B.incl q), (B.xy z).2=u (d z) := by
    filter_upwards [d.open_source.mem_nhds hx] with z hz
    calc
      (B.xy z).2 = (B.xy (d.symm (d z))).2 := by rw [d.left_inv hz]
      _ = _ := rfl
  have pu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω u (d (B.incl q)) := (spinBranchLocalSquareRoot_analytic (y:=y) ax).contDiffAt.contMDiffAt
  have yh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z=>(B.xy z).2) (B.incl q) :=
    (pu.comp (B.incl q) dc).congr_of_eventuallyEq dy
  have xe : B.X=d := by
    funext z
    cases z using OnePoint.rec <;> rfl
  have dx : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω B.X (B.incl q) := xe ▸ dc
  have ny : y≠0 := fun h=>(spinBranchPolynomial_ne_zero B.S x).mpr ax (by simpa [y,h] using q.property.symm)
  have nP := (spinBranchPolynomial_ne_zero D x).mpr (fun h=>ax (sub h))
  have pp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (spinBranchPolynomial D) (B.X (B.incl q)) := (spinBranchPolynomial_analytic D x).contDiffAt.contMDiffAt
  have dw : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (B.weight D) (B.incl q) :=
    (pp.comp _ dx).div₀ yh ny
  refine ⟨spinWeightedDifferential_holomorphic dw dx,?_⟩
  rw [differential,xe]
  exact spinCoordinateDifferential_unit (B.finiteChart_maximal a) hx (div_ne_zero nP ny)

theorem differential_in_parameter {D : Finset ℂ} {d : OpenPartialHomeomorph B.Curve ℂ}
    (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω B.Curve) {z : B.Curve} (hz : z∈d.source)
    (param : ℂ → ℂ × ℂ) (hol : DifferentiableAt ℂ (fun w=>(param w).1) (d z))
    (inv : ∀ᶠ x in 𝓝 z,B.xy x=param (d x)) :
    B.differential D z=spinCanonicalPullback D param (d z) • mfderiv 𝓘(ℂ) 𝓘(ℂ) d z := by
  have j : B.X=ᶠ[𝓝 z] (fun w=>(param w).1) ∘ d := inv.mono fun _ h=>congrArg Prod.fst h
  rw [differential,spinWeightedDifferential_read hd hz _ _ hol j]
  congr 1
  change (spinBranchPolynomial D (B.xy z).1/(B.xy z).2)*_=_
  rw [inv.self_of_nhds]
  unfold spinCanonicalPullback
  ring

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.differential_regular
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.differential_in_parameter
