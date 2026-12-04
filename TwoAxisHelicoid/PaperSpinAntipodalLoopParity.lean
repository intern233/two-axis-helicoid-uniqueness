import TwoAxisHelicoid.PaperSmoothPlanarFiberParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory Complex SmoothPlanarSpin
open scoped Topology

private theorem antipode_free (z:Circle): circleAntipode z≠z := by
  intro h
  have e:=congrArg ((↑):Circle→ℂ) h
  exact Circle.coe_ne_zero z (by change -(z:ℂ)=(z:ℂ) at e;linear_combination -(1/2:ℂ)*e)

theorem spin_antipodal_circle_halves {a b:Circle} (p:Path a b) (q:Path b a)
    (anti:∀t:unitInterval,q t= -p t) : actualCircleSquareParity (geometricLoopHomologyClass (p.trans q))=1 := by
  classical
  obtain ⟨u,hu⟩:=circle_square_surjective a
  let cover:=circle_square_isCoveringMap
  let g:C(unitInterval,Circle):=cover.liftPath p u (p.source.trans hu.symm)
  have hg (t:unitInterval):(g t)^2=p t := congrFun (cover.liftPath_lifts p u (p.source.trans hu.symm)) t
  let v:=g 1/g 0
  have join:v*g 0=g 1 := div_mul_cancel _ _
  have vb:v^2= -1 := by
    change (g 1/g 0)^2= -1
    rw [div_pow,hg,hg,p.target,p.source]
    have ba:b= -a := q.source.symm.trans ((anti 0).trans (congrArg Neg.neg p.source))
    rw [ba]
    apply Circle.ext
    change -(a:ℂ)/(a:ℂ)= -1
    field_simp
  let P:Path (g 0) (g 1):=⟨g,rfl,rfl⟩
  let Q:Path (g 1) (v*g 1):=⟨⟨fun t=>v*g t,continuous_const.mul g.continuous⟩,join,rfl⟩
  let lift:=P.trans Q
  have qsq (t:unitInterval):(Q t)^2=q t := by
    change (v*g t)^2=q t
    rw [mul_pow,vb,hg,anti]
    simp
  have lifted (t:unitInterval):(lift t)^2=p.trans q t := by
    simp only [lift,Path.trans_apply]
    split_ifs
    · apply hg
    · apply qsq
  have no:lift 1 ≠ lift 0 := by
    rw [lift.target,lift.source,←join,←mul_assoc,←sq,vb,neg_one_mul]
    exact antipode_free _
  have eval:=doubleCoverMonodromyH1_loop (fun z:Circle=>z^2) cover circle_square_surjective antipode_free circle_square_fibers (p.trans q) lift.toContinuousMap lifted
  change actualCircleSquareParity (geometricLoopHomologyClass (p.trans q))=_ at eval
  rw [eval]
  simp only [doubleCoverFiberDiff,show ¬lift.toContinuousMap 1=lift.toContinuousMap 0 from no,ite_false]
 
theorem spin_antipodal_nonzero_halves {a b:PuncturedComplexSpinFiber} (p:Path a b) (q:Path b a)
    (anti:∀t:unitInterval,(q t:ℂ)= -(p t:ℂ)) : puncturedSpinParity (geometricLoopHomologyClass (p.trans q))=1 := by
  change actualCircleSquareParity (geometricSingularH1Map spinFiberUnitDirection _) = 1
  rw [geometricLoopHomologyClass_map,Path.map_trans]
  apply spin_antipodal_circle_halves
  intro t
  apply Circle.ext
  change (q t:ℂ)/(‖(q t:ℂ)‖:ℂ) = -((p t:ℂ)/(‖(p t:ℂ)‖:ℂ))
  rw [anti,norm_neg,neg_div]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_antipodal_nonzero_halves
