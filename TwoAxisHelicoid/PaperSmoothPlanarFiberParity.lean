import TwoAxisHelicoid.PaperSmoothPlanarFiberH1
import TwoAxisHelicoid.PaperSmoothPlanarDirection
noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology CategoryTheory Complex
open scoped Topology

def spinFiberUnitDirection : C(PuncturedComplexSpinFiber,Circle) :=
  ⟨fun z => unitComplexDirection z.1 z.2,unitComplexDirection_continuous continuous_subtype_val (fun z => z.2)⟩

def puncturedSpinParity : geometricSingularH1 PuncturedComplexSpinFiber ⟶ spinCoefficient :=
  geometricSingularH1Map spinFiberUnitDirection ≫ actualCircleSquareParity

theorem puncturedSpinParity_hits_one : ∃ c, puncturedSpinParity c = 1 := by
  let θ : C(unitInterval,ℝ) := ⟨fun t => 2*Real.pi*t.1,by fun_prop⟩
  let w : C(unitInterval,Circle) := ⟨fun t => Circle.exp (θ t),Circle.exp.continuous.comp θ.continuous⟩
  have closed : w 1 = w 0 := by simp [w,θ]
  let p := circleLoopPath w closed
  let i : C(Circle,PuncturedComplexSpinFiber) := ⟨fun z => ⟨z,Circle.coe_ne_zero z⟩,
    continuous_subtype_val.subtype_mk _⟩
  refine ⟨geometricSingularH1Map i (geometricLoopHomologyClass p),?_⟩
  have eq : spinFiberUnitDirection.comp i=ContinuousMap.id Circle := by
    ext1 t
    apply Circle.ext
    change (t:ℂ)/(‖(t:ℂ)‖:ℂ) = (t:ℂ)
    rw [Circle.norm_coe,Complex.ofReal_one,div_one]
  change actualCircleSquareParity ((geometricSingularH1Map i ≫ geometricSingularH1Map spinFiberUnitDirection) (geometricLoopHomologyClass p)) = 1
  rw [←singular_mod_two_map_comp,eq,singular_mod_two_map_id]
  change actualCircleSquareParity (geometricLoopHomologyClass (circleLoopPath w closed))=1
  rw [actualCircleSquareParity_eq_winding]
  have wind := circleLoopWinding_eq_lift w closed θ (fun _ => rfl)
  have n : circleLoopWinding w closed = 1 := by
    exact_mod_cast (show (circleLoopWinding w closed:ℝ) = 1 by
      rw [wind]
      dsimp [θ]
      field_simp [Real.pi_ne_zero]
      norm_num)
  rw [n,Int.cast_one]

/-- Every nonzero character on the punctured fiber is its actual mod-two
angle winding. -/
theorem puncturedSpinParity_unique (g : geometricSingularH1 PuncturedComplexSpinFiber ⟶ spinCoefficient)
    (hit : ∃ c,g c = 1) : g = puncturedSpinParity := by
  obtain ⟨z,span⟩ := punctured_spin_fiber_h1_cyclic
  have ev (f : geometricSingularH1 PuncturedComplexSpinFiber ⟶ spinCoefficient) (one : ∃ c,f c=1) :
      f z = 1 := by
    apply (zmod_two_cases _).resolve_left
    intro zero
    obtain ⟨a,ha⟩ := one
    obtain ⟨v,rfl⟩ := span a
    rw [map_smul,zero,smul_zero] at ha
    exact zero_ne_one ha
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨v,rfl⟩ := span a
  change g (v • z) = puncturedSpinParity (v • z)
  rw [map_smul,map_smul,ev g hit,ev puncturedSpinParity puncturedSpinParity_hits_one]

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.puncturedSpinParity_unique
