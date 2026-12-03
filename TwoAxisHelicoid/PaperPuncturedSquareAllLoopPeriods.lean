import TwoAxisHelicoid.PaperOppositeEdgePerimeterPrimitive
import TwoAxisHelicoid.SpinGeneratorCoreRetraction
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function
open scoped Topology
noncomputable section

/-- Every loop in a genuine punctured fundamental square has zero period
after projection to the torus, for every compatible system of local
primitives. The loop can have arbitrary winding and merely be continuous. -/
theorem punctured_square_all_loop_periods_zero {ι:Type*} (L:PeriodPair)
    (A:LocalComplexPrimitiveSystem (PuncturedPeriodTorus L) ι)
    (γ:C(ℝ,SpinPuncturedSquare)) {s t:ℝ} (cl:γ s=γ t):
    let P:C(SpinPuncturedSquare,PuncturedPeriodTorus L):=⟨puncturedSpinSquareProjection L,(puncturedSpinSquareProjection_isQuotientMap L).continuous⟩
    A.pathIncrement (P.comp γ) s t=0:=by
  let P:C(SpinPuncturedSquare,PuncturedPeriodTorus L):=⟨puncturedSpinSquareProjection L,(puncturedSpinSquareProjection_isQuotientMap L).continuous⟩
  let c:=LocalComplexPrimitiveSystem.clampToUnitInterval
  let Z:C(ℝ×ℝ,SpinPuncturedSquare):=⟨fun z=>squareRadialFlow (c z.1) (γ z.2),
    squareRadialFlow_continuous.comp ((c.continuous.comp continuous_fst).prodMk (γ.continuous.comp continuous_snd))⟩
  let β:C(ℝ,SpinPuncturedSquare):=⟨fun u=>squareRadialFlow 1 (γ u),squareRadialFlow_continuous.comp (continuous_const.prodMk γ.continuous)⟩
  have h:=A.increment_free_homotopy (P.comp Z) 0 1 s t (fun u=>by change P (squareRadialFlow (c u) (γ s))=P (squareRadialFlow (c u) (γ t));rw [cl])
  have rs:(P.comp Z).comp ⟨fun v=>(0,v),continuous_const.prodMk continuous_id⟩=P.comp γ:=by
    apply ContinuousMap.ext
    intro v
    change P (squareRadialFlow (c 0) (γ v))=P (γ v)
    rw [show c 0=0 from Set.projIcc_left zero_le_one,squareRadialFlow_zero]
  have rt:(P.comp Z).comp ⟨fun v=>(1,v),continuous_const.prodMk continuous_id⟩=P.comp β:=by
    apply ContinuousMap.ext
    intro v
    change P (squareRadialFlow (c 1) (γ v))=P (squareRadialFlow 1 (γ v))
    rw [show c 1=1 from Set.projIcc_right zero_le_one]
  rw [rs,rt] at h
  change A.pathIncrement (P.comp γ) s t=0
  rw [h]
  let x:C(ℝ,unitInterval):=⟨fun u=>(β u).1.1,(continuous_subtype_val.comp β.continuous).fst⟩
  let y:C(ℝ,unitInterval):=⟨fun u=>(β u).1.2,(continuous_subtype_val.comp β.continuous).snd⟩
  let H: C(unitInterval,PuncturedPeriodTorus L):=(puncturedTorusGeneratorLoop L 0).toContinuousMap
  let V: C(unitInterval,PuncturedPeriodTorus L):=(puncturedTorusGeneratorLoop L 1).toContinuousMap
  obtain ⟨f,g,dev⟩:=A.perimeter_development (P.comp β) x y H V
    (fun u=>squareRadialFlow_perimeter (γ u)) (fun u side=>by
      apply Subtype.ext
      change spinSquareTorusMap L (x u,y u)=(puncturedTorusGeneratorLoop L 0 (x u)).1
      rcases side with eq|eq
      · rw [eq,spinSquareTorusMap_bottom]
      · rw [eq,spinSquareTorusMap_top]) (fun u side=>by
      apply Subtype.ext
      change spinSquareTorusMap L (x u,y u)=(puncturedTorusGeneratorLoop L 1 (y u)).1
      rcases side with eq|eq
      · rw [eq,spinSquareTorusMap_left]
      · rw [eq,spinSquareTorusMap_right])
  rw [A.increment_of_development _ dev]
  have st:β s=β t:=congrArg (squareRadialFlow 1) cl
  have xst:x s=x t:=congrArg (fun u:SpinPuncturedSquare=>u.1.1) st
  have yst:y s=y t:=congrArg (fun u:SpinPuncturedSquare=>u.1.2) st
  simp only [xst,yst,sub_self]

end
end TwoAxisHelicoid.Paper
