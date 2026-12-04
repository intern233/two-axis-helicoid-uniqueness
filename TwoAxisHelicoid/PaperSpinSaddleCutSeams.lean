import TwoAxisHelicoid.PaperSpinSaddleClosedPieces

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Complex Filter Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinSaddleCutDirection (sw n last:Bool) : Bool × Bool :=
  let k:=if sw then !n else n
  if last then (!k,k) else (!n,!n)

def spinSaddleCutEndpoint (last:Bool) : Icc (0:ℝ) 1 :=
  if last then ⟨1,by constructor <;> norm_num⟩ else ⟨0,by constructor <;> norm_num⟩

theorem spinSaddleCutDirection_surjective (sw:Bool) : Function.Surjective (fun p:Bool×Bool=>spinSaddleCutDirection sw p.1 p.2) := by
  intro ⟨u,v⟩
  cases sw <;> cases u <;> cases v <;> decide

theorem spinSaddleExteriorCoordinates_endpoints {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {f:Y→ℝ} {h a:ℝ} {c:PartialDiffeomorph Rp Rp Y ℂ ∞} {I:Type} {sw:Bool}
    (D:SpinSaddleExteriorCoordinates f h a c sw I) (ap:0<a) (n last:Bool) :
    (D.outside (Sum.inr (n,spinSaddleCutEndpoint last))).1=c.symm (spinMorseArmPoint (spinSaddleCutDirection sw n last) (3*a)) := by
  have pos:0<3*a:=by positivity
  have gp:=spinSaddleGraph_tails (e:=D.smoothing) ap (show 2*a≤|3*a| by rw [abs_of_pos pos];linarith)
  have gn:=spinSaddleGraph_tails (e:=D.smoothing) ap (show 2*a≤|-(3*a)| by rw [abs_neg,abs_of_pos pos];linarith)
  rw [abs_of_pos pos] at gp
  rw [abs_neg,abs_of_pos pos] at gn
  rw [D.arc_value]
  cases last
  · change (D.arcs n).path 0=_
    rw [(D.arcs n).leftGerm.self_of_nhds]
    simp only [add_zero]
    apply congrArg c.symm
    cases n <;> apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,spinMorseArmPoint,spinMorseArmSign,spinSaddleCutDirection,gp]
  · change (D.arcs n).path 1=_
    rw [(D.arcs n).rightGerm.self_of_nhds]
    simp only [sub_self,add_zero]
    apply congrArg c.symm
    cases sw <;> cases n <;> apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,spinMorseArmPoint,spinMorseArmSign,spinSaddleCutDirection,gn]

theorem spinSaddleEdge_is_arm {z:ℂ} {a:ℝ} (diag:z.re^2=z.im^2) (rad:spinMorseCrossRadius z=3*a) :
    ∃ (i:Bool×Bool), z=spinMorseArmPoint i (3*a) := by
  have eq:|z.re|=|z.im|:=(sq_eq_sq_iff_abs_eq_abs z.re z.im).mp diag
  have rx:|z.re|=3*a:=by simpa only [spinMorseCrossRadius,←eq,max_self] using rad
  refine ⟨(decide (0<z.re),decide (0<z.im)),Complex.ext ?_ ?_⟩
  · change z.re=spinMorseArmSign (decide (0<z.re))*(3*a)
    rw [←rx,spinMorseArm_sign_read]
  · change z.im=spinMorseArmSign (decide (0<z.im))*(3*a)
    rw [←rx,eq,spinMorseArm_sign_read]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleExteriorCoordinates_endpoints
#print axioms TwoAxisHelicoid.Paper.spinSaddleEdge_is_arm
