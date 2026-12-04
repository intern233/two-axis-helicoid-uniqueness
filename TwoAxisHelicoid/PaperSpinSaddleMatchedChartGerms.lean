import TwoAxisHelicoid.PaperSpinSaddleSeamParameterGerms

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Complex Metric Filter Manifold Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f w:Y→ℝ} {g v:Z→ℝ} {h j s a d:ℝ} {cy:PartialDiffeomorph Rp Rp Y ℂ ∞} {cz:PartialDiffeomorph Rp Rp Z ℂ ∞}
  {I:Type} {sw:Bool} (K:SpinSaddleCutData f w h s a cy) (D:SpinSaddleExteriorCoordinates f h a cy sw I)
  (L:SpinSaddleCutData g v j 1 a cz) (E:SpinSaddleExteriorCoordinates g j a cz true Empty)

def spinSaddleChartTransfer (cy:PartialDiffeomorph Rp Rp Y ℂ ∞) (cz:PartialDiffeomorph Rp Rp Z ℂ ∞) (sw:Bool) (k:ℝ) (u:Y×ℝ) : Z×ℝ :=
  (cz.symm (spinSaddleCoordinateOrder sw (cy u.1)),k*u.2)

theorem spinSaddleChartTransfer_smooth (sw:Bool) (k:ℝ) (u:Y×ℝ) (ys:u.1∈cy.source) (zt:spinSaddleCoordinateOrder sw (cy u.1)∈cz.target) :
    ContMDiffAt RI RI ∞ (spinSaddleChartTransfer cy cz sw k) u := by
  have f:ContMDiffAt RI Rp ∞ (fun b:Y×ℝ=>cy b.1) u:=
    (cy.contMDiffOn_toFun.contMDiffAt (cy.open_source.mem_nhds ys)).comp u contMDiffAt_fst
  have o:ContMDiffAt RI Rp ∞ (fun b:Y×ℝ=>spinSaddleCoordinateOrder sw (cy b.1)) u:=
    (spinSaddleCoordinateOrder_smooth sw).contMDiff.contMDiffAt.comp u f
  exact ((cz.contMDiffOn_invFun.contMDiffAt (cz.open_target.mem_nhds zt)).comp u o).prodMk (contMDiffAt_const.mul contMDiffAt_snd)

theorem spinSaddleChartTransfer_insertCore (ss:s*s=1) (u:spinSaddleClosedCore s a d) :
    let z:=L.insertCore (spinSaddleNormalizeCore sw ss u)
    let y:=K.insertCore u
    let k:=spinSaddleTimeSign sw s
    spinSaddleChartTransfer cy cz sw k y.1=z.1 ∧ spinSaddleChartTransfer cz cy sw k z.1=y.1 := by
  let N:=spinSaddleNormalizeCore (a:=a) (d:=d) sw ss
  have wt:u.1.1∈cy.target:=K.disk (spinMorseSquare_into_disk (by linarith [K.room] : 2*(3*a)<K.R) u.2.1)
  have zt:(N u).1.1∈cz.target:=L.disk (spinMorseSquare_into_disk (by linarith [L.room] : 2*(3*a)<L.R) (N u).2.1)
  dsimp only
  constructor
  · apply Prod.ext
    swap
    · rfl
    change cz.symm (spinSaddleCoordinateOrder sw (cy (cy.symm u.1.1)))=_
    rw [spinMorsePartial_right_inv cy wt]
    rfl
  · apply Prod.ext
    · change cy.symm (spinSaddleCoordinateOrder sw (cz (cz.symm (N u).1.1)))=_
      rw [spinMorsePartial_right_inv cz zt]
      exact congrArg cy.symm (spinSaddleCoordinateOrder_involutive sw _)
    · change spinSaddleTimeSign sw s*(spinSaddleTimeSign sw s*u.1.2)=u.1.2
      rw [←mul_assoc,spinSaddleTimeSign_sq ss sw,one_mul]

include K L in
theorem spinSaddleChartTransfer_arcGerm (ss:s*s=1) (n last:Bool) :
    ∀ᶠ b in 𝓝 ((spinSaddleCutEndpoint last):ℝ),∀t:ℝ,
      let y:=((D.arcs n).path b,t)
      let z:=((E.arcs n).path b,spinSaddleTimeSign sw s*t)
      let k:=spinSaddleTimeSign sw s
      spinSaddleChartTransfer cy cz sw k y=z ∧ spinSaddleChartTransfer cz cy sw k z=y := by
  filter_upwards [spinSaddle_arc_parameter_germ D K.positive n last,spinSaddle_arc_chart_germ K D n last,
    spinSaddle_arc_parameter_germ E L.positive n last,spinSaddle_arc_chart_germ L E n last] with b yh yc zh zc
  intro t
  constructor
  · apply Prod.ext
    swap
    · rfl
    change cz.symm (spinSaddleCoordinateOrder sw (cy ((D.arcs n).path b)))=(E.arcs n).path b
    rw [yc,spinSaddleCoordinateOrder_pin,zh]
  · apply Prod.ext
    · change cy.symm (spinSaddleCoordinateOrder sw (cz ((E.arcs n).path b)))=(D.arcs n).path b
      rw [zc,←spinSaddleCoordinateOrder_pin sw n last (spinSaddleSeamRadius a last b),spinSaddleCoordinateOrder_involutive sw,yh]
    · change spinSaddleTimeSign sw s*(spinSaddleTimeSign sw s*t)=t
      rw [←mul_assoc,spinSaddleTimeSign_sq ss sw,one_mul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleChartTransfer_arcGerm
