import TwoAxisHelicoid.PaperSpinSaddleCutSquare
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Complex
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_saddle_square_is_exactly_two_open_arcs {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (disk:c.target=ball 0 R) (small:7*a<R) (f:Y→ℝ) (h:ℝ) (i:Bool) :
    spinSaddleResolvedFiber f h c a e i ∩ spinSaddleCutSquare c a=
      ⋃n:Bool,spinSaddlePhysicalArm c a e i n '' Ioo (-(3*a)) (3*a) := by
  let U:=Ioo (-(3*a)) (3*a)
  have absn {r:ℝ} (hr:r∈U):|r|<3*a:=abs_lt.mpr hr
  ext y
  constructor
  · rintro ⟨hy,ys,xr,yi⟩
    have even (t:ℝ):spinSaddleGraph a e (-t)=spinSaddleGraph a e t:=spin_saddle_graph_even a e t
    let z:=c y
    have place (n:Bool) (t:ℝ) (ht:t∈U)
        (eq:(if n then -(spinSaddleAxisJet a e i t).1 else (spinSaddleAxisJet a e i t).1)=z):
        y∈⋃n:Bool,spinSaddlePhysicalArm c a e i n '' U := by
      refine mem_iUnion.mpr ⟨n,t,ht,?_⟩
      change c.symm _=y
      exact (congrArg c.symm eq).trans (c.left_inv ys)
    have xc:z.re∈U:=abs_lt.mp xr
    have yc:z.im∈U:=abs_lt.mp yi
    have flip {x:ℝ} (hx:x∈U): -x∈U:=abs_lt.mp (by rw [abs_neg];exact absn hx)
    rcases hy with hy|⟨_,hy⟩
    · exact False.elim (hy.1 ys)
    · cases i
      · change z.im=spinSaddleGraph a e z.re ∨ z.im= -spinSaddleGraph a e z.re at hy
        rcases hy with plus|minus
        · apply place false z.re xc
          apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddleNegativeJet,plus]
        · apply place true (-z.re) (flip xc)
          apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddleNegativeJet,even,minus]
      · change z.re=spinSaddleGraph a e z.im ∨ z.re= -spinSaddleGraph a e z.im at hy
        rcases hy with plus|minus
        · apply place false z.im yc
          apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,plus]
        · apply place true (-z.im) (flip yc)
          apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,even,minus]
  · intro hit
    obtain ⟨n,t,ht,rfl⟩:=mem_iUnion.mp hit
    let z:=if n then -(spinSaddleAxisJet a e i t).1 else (spinSaddleAxisJet a e i t).1
    have st:|t|≤4*a:=by linarith [absn ht]
    have inDisk:z∈c.target :=by
      rw [disk,mem_ball,dist_zero_right]
      have bound:=(spin_saddle_axis_jet_bound ap ep ea st i).1.trans small
      cases n
      · exact bound
      · simpa only [z,ite_true,norm_neg] using bound
    have src:c.symm z∈c.source:=c.map_target inDisk
    have cord:c (c.symm z)=z:=c.right_inv inDisk
    have graph:|spinSaddleGraph a e t|<3*a:=by rw [abs_of_pos (spin_saddle_graph_cut ap ep ea t).1];exact (spin_saddle_graph_cut ap ep ea t).2.mpr (absn ht)
    change c.symm z∈spinSaddleResolvedFiber f h c a e i ∧ c.symm z∈spinSaddleCutSquare c a
    refine ⟨Or.inr ⟨src,?_⟩,src,?_,?_⟩
    · rw [cord]
      cases i <;> cases n <;> simp [z,spinSaddleAxisJet,spinSaddleNegativeJet,spinSaddlePositiveJet,spin_saddle_graph_even]
    · rw [cord]
      cases i <;> cases n <;> simp [z,spinSaddleAxisJet,spinSaddleNegativeJet,spinSaddlePositiveJet,graph,absn ht]
    · rw [cord]
      cases i <;> cases n <;> simp [z,spinSaddleAxisJet,spinSaddleNegativeJet,spinSaddlePositiveJet,graph,absn ht]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_square_is_exactly_two_open_arcs
