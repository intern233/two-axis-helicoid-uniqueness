import TwoAxisHelicoid.PaperLocalToGlobalNullSpin
import TwoAxisHelicoid.PlaneOrientationCircleDegree
noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology CategoryTheory
open scoped Topology

variable {X : Type} [TopologicalSpace X]

def singularLoopClassQuotient {x : X} (p : Path.Homotopic.Quotient x x) : geometricSingularH1 X :=
  Quotient.lift geometricLoopHomologyClass (fun _ _ h=>generalLoopClass_homotopic h) p

/-- Degree-one mod-two singular Hurewicz, on the actual fundamental group. -/
def geometricModTwoHurewicz (x : X) : FundamentalGroup X x →* Multiplicative (geometricSingularH1 X) where
  toFun p := Multiplicative.ofAdd (singularLoopClassQuotient p.toPath)
  map_one' := generalLoopClass_refl x
  map_mul' p q := by
    change singularLoopClassQuotient (q.toPath.trans p.toPath) =
      singularLoopClassQuotient p.toPath + singularLoopClassQuotient q.toPath
    generalize p.toPath = a
    generalize q.toPath = b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        exact (generalLoopClass_trans b a).trans (add_comm _ _)

def fundamentalCircleGenerator : geometricSingularH1 OrientationCircle :=
  geometricLoopHomologyClass (AddCircle.zsmulLoop (1:ℝ) 0 1)

/-- The actual mod-two singular first homology of the circle is spanned by
its single geometric traversal. -/
theorem fundamentalCircleGenerator_spans (c : geometricSingularH1 OrientationCircle) :
    ∃ a : ZMod 2, c = a • fundamentalCircleGenerator := by
  let b : OrientationCircle := ((0:ℝ):OrientationCircle)
  obtain ⟨p,rfl⟩ := geometricSingularH1_representedByLoop b c
  let P : FundamentalGroup OrientationCircle b := .of (.mk p)
  let G : FundamentalGroup OrientationCircle b := .of (.mk (AddCircle.zsmulLoop (1:ℝ) 0 1))
  let n := AddCircle.windingNumber P
  let e := AddCircle.windingNumberIso b
  have eg : e G = Multiplicative.ofAdd (1:ℤ) := AddCircle.windingNumber_zsmulLoop 0 1
  have eq : P = G ^ n := by
    apply e.injective
    rw [map_zpow,eg]
    change n = n • (1:ℤ)
    simp
  have out := congrArg (geometricModTwoHurewicz b) eq
  rw [map_zpow] at out
  refine ⟨(n:ZMod 2),?_⟩
  rw [Int.cast_smul_eq_zsmul]
  exact out

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.fundamentalCircleGenerator_spans
