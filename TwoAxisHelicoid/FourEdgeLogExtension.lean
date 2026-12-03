module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

namespace TwoAxisHelicoid
open Complex Topology
open scoped unitInterval

/-- Extend four compatible complex logarithms on the sides of a square
to one continuous function. Its exponential has the prescribed four
restrictions. The interior need not have a prescribed map. -/
theorem four_edge_log_extension (B T L R : C(I,ℂ))
    (bl : B 0=L 0) (br : B 1=R 0) (tl : T 0=L 1) (tr : T 1=R 1) :
    ∃ K : C(I × I,ℂ), (∀ x, K (x,0)=B x ∧ K (x,1)=T x) ∧
      ∀ y, K (0,y)=L y ∧ K (1,y)=R y := by
  let w (y : I) := ((y:ℝ):ℂ)
  let base (x y : I) := (1-w y)*B x+w y*T x
  let extend (q : I × I) := base q.1 q.2+(1-w q.1)*(L q.2-base 0 q.2)+w q.1*(R q.2-base 1 q.2)
  have cw : Continuous w := continuous_ofReal.comp continuous_subtype_val
  have cb : Continuous (fun p : I × I => base p.1 p.2) :=
    ((continuous_const.sub (cw.comp continuous_snd)).mul (B.continuous.comp continuous_fst)).add
      ((cw.comp continuous_snd).mul (T.continuous.comp continuous_fst))
  have ce : Continuous extend := (cb.add ((continuous_const.sub (cw.comp continuous_fst)).mul
    ((L.continuous.comp continuous_snd).sub (cb.comp (continuous_const.prodMk continuous_snd))))).add
    ((cw.comp continuous_fst).mul ((R.continuous.comp continuous_snd).sub (cb.comp (continuous_const.prodMk continuous_snd))))
  refine ⟨⟨extend,ce⟩,fun x => ?_,fun y => ?_⟩
  · change extend (x,0)=B x ∧ extend (x,1)=T x
    simp [extend,base,w,bl,br,tl,tr]
  · change extend (0,y)=L y ∧ extend (1,y)=R y
    constructor <;> simp [extend,w]

/-- Every continuous nonvanishing complex chord indexed by one interval
has a continuous logarithm. -/
theorem interval_chord_log (c : C(I,ℂ)) (non : ∀ s, c s≠0) :
    ∃ k : C(I,ℂ), ∀ s, exp (k s)=c s := by
  let E := {z : ℂ // z≠0}
  let π := fun w : ℂ => (⟨exp w,exp_ne_zero w⟩:E)
  have cov : IsCoveringMap π := Complex.isCoveringMap_exp
  let A : C(I,E) := ⟨fun s => ⟨c s,non s⟩,c.continuous.subtype_mk _⟩
  have start : A 0=π (log (c 0)) := Subtype.ext (exp_log (non 0)).symm
  let k := cov.liftPath A (log (c 0)) start
  exact ⟨k,fun s => congrArg Subtype.val (congrFun (cov.liftPath_lifts A (log (c 0)) start) s)⟩

end TwoAxisHelicoid
