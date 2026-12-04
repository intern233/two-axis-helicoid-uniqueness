import TwoAxisHelicoid.PaperSpinOrientedSaddleFamilies
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Complex
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_saddle_graph_cut {a e:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2) (t:ℝ):
    0<spinSaddleGraph a e t ∧ (spinSaddleGraph a e t<3*a ↔ |t|<3*a) := by
  have gp:0<spinSaddleGraph a e t:=Real.sqrt_pos.mpr (spinSaddleGraph_positive ap ep t)
  refine ⟨gp,?_⟩
  by_cases large:2*a≤|t|
  · rw [spinSaddleGraph_tails ap large]
  · have tiny:|t|<2*a:=lt_of_not_ge large
    have sqb:=mul_self_lt_mul_self (abs_nonneg t) tiny
    have B:=spinSaddleGraph_square ap ep t
    have ee:=mul_le_mul_of_nonneg_left (spinSaddleBump_bounds a t).2 ep.le
    have ub:spinSaddleGraph a e t<3*a:=by
      by_contra! bad
      have b:=mul_self_le_mul_self (show 0≤3*a by positivity) bad
      nlinarith [sq_abs t,sq_pos_of_pos ap]
    exact ⟨fun _=>by linarith,fun _=>ub⟩

def spinSaddleCutSquare (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (a:ℝ):Set Y :=
  {y | y∈c.source ∧ |(c y).re|<3*a ∧ |(c y).im|<3*a}

theorem spin_saddle_fibers_agree_off_square {a e:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (f:Y→ℝ) (h:ℝ) :
    spinSaddleResolvedFiber f h c a e true \ spinSaddleCutSquare c a=
      spinSaddleResolvedFiber f h c a e false \ spinSaddleCutSquare c a := by
  ext y
  apply and_congr_left
  intro no
  by_cases ys:y∈c.source
  · let x:=(c y).re
    let t:=(c y).im
    have out:¬(|x|<3*a ∧ |t|<3*a):=fun ht=>no ⟨ys,ht⟩
    have symm {v w:ℝ} (away:¬(|v|<3*a ∧ |w|<3*a)) (rel:v=spinSaddleGraph a e w ∨ v= -spinSaddleGraph a e w):
        |v|=|w| ∧ 3*a≤|w| := by
      have eq:|v|=spinSaddleGraph a e w:=by rcases rel with eq|eq <;> simp [eq,abs_of_pos (spin_saddle_graph_cut ap ep ea w).1]
      have wb:3*a≤|w|:=le_of_not_gt (fun m=>away ⟨eq ▸ (spin_saddle_graph_cut ap ep ea w).2.mpr m,m⟩)
      exact ⟨eq.trans (spinSaddleGraph_tails ap (by linarith)),wb⟩
    have swap {v w:ℝ} (away:¬(|v|<3*a ∧ |w|<3*a)) (rel:v=spinSaddleGraph a e w ∨ v= -spinSaddleGraph a e w):
        w=spinSaddleGraph a e v ∨ w= -spinSaddleGraph a e v := by
      obtain ⟨eq,wb⟩:=symm away rel
      rw [spinSaddleGraph_tails ap (show 2*a≤|v| by linarith),eq]
      rcases le_total 0 w with pos|neg
      · exact Or.inl (abs_of_nonneg pos).symm
      · exact Or.inr (by rw [abs_of_nonpos neg,neg_neg])
    simp only [spinSaddleResolvedFiber,mem_ofPred_eq,ys,not_true_eq_false,false_and,false_or,true_and,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨swap out,swap (fun ht=>out ⟨ht.2,ht.1⟩)⟩
  · simp [spinSaddleResolvedFiber,ys]

theorem spin_saddle_physical_arms_disjoint {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (disk:c.target=ball 0 R) (small:7*a<R) (i:Bool):
    Disjoint (spinSaddlePhysicalArm c a e i false '' Icc (-(4*a)) (4*a))
      (spinSaddlePhysicalArm c a e i true '' Icc (-(4*a)) (4*a)) := by
  apply disjoint_left.mpr
  rintro y ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
  have tgt (t:ℝ) (ht:t∈Icc (-(4*a)) (4*a)): (spinSaddleAxisJet a e i t).1∈c.target := by
    rw [disk,mem_ball,dist_zero_right];exact (spin_saddle_axis_jet_bound ap ep ea (abs_le.mpr ht) i).1.trans small
  have tw: -(spinSaddleAxisJet a e i w).1∈c.target:=by rw [disk,mem_ball,dist_zero_right,norm_neg];exact (spin_saddle_axis_jet_bound ap ep ea (abs_le.mpr hw) i).1.trans small
  have orig:=congrArg c eq
  change c (c.symm (-(spinSaddleAxisJet a e i w).1))=c (c.symm (spinSaddleAxisJet a e i v).1) at orig
  have distinct: -(spinSaddleAxisJet a e i w).1=(spinSaddleAxisJet a e i v).1:=(c.right_inv tw).symm.trans (orig.trans (c.right_inv (tgt v hv)))
  have gw:=(spin_saddle_graph_cut ap ep ea w).1
  have gv:=(spin_saddle_graph_cut ap ep ea v).1
  cases i
  · have eq:=congrArg Complex.im distinct;simp [spinSaddleAxisJet,spinSaddleNegativeJet] at eq;linarith
  · have eq:=congrArg Complex.re distinct;simp [spinSaddleAxisJet,spinSaddlePositiveJet] at eq;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_fibers_agree_off_square
#print axioms TwoAxisHelicoid.Paper.spin_saddle_physical_arms_disjoint
