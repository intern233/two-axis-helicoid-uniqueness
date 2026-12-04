import TwoAxisHelicoid.PaperConormalLogEquation
import TwoAxisHelicoid.PaperOpenPhysicalSheetFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- The physical smooth graph realized in the conformal minimal leaf
satisfies the exact variable-coefficient logarithmic equation. -/
theorem physical_log_minimal_equation_of_realized_sheet
    (m:E3)(unit:‖m‖=1)(Y Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(b:ℝ)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    (cY:Continuous Y)(ins:∀w,Y w∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (u:ℂ→ℝ)(U:Set ℂ)(op:IsOpen U)(conn:IsPreconnected U)
    (sm:∀z∈U,ContDiffAt ℝ ∞ Y z ∧ ContDiffAt ℝ ∞ u z)
    (graph:∀w∈U,Y w=((normalReferencePlaneCoordinates unit (Complex.exp w)):E3)+u w • m):
    ∀z∈U,physicalLogMinimalEquation u z:=by
  obtain ⟨σ,sg,law⟩:=connected_realized_log_sheet_flux m unit Y Z F φ 1 b zero_lt_one emb geo an rep cY ins
    u U op conn sm (by simpa only [Complex.ofReal_one,mul_one] using graph)
  have sn:σ≠0:=by rcases sg with rfl|rfl <;> norm_num
  let p:=parabolicD 0 u
  let q:=parabolicD 1 u
  let E(w:ℂ):=Real.exp (-2*w.re)
  let W(w:ℂ):=Real.sqrt (1+E w*(p w^2+q w^2))
  have pos(w:ℂ):0 < 1+E w*(p w^2+q w^2):=by have ep:0<E w:=Real.exp_pos _;positivity
  have identity(w:ℂ):W w=Real.sqrt (1+((fderiv ℝ u w 1)^2+(fderiv ℝ u w I)^2)/‖Complex.exp w*(1:ℂ)‖^2):=by
    change Real.sqrt (1+Real.exp (-2*w.re)*((fderiv ℝ u w 1)^2+(fderiv ℝ u w I)^2))=_
    rw [mul_one,Complex.norm_exp,show -2*w.re= -(2*w.re) by ring,Real.exp_neg,
      show Real.exp (2*w.re)=(Real.exp w.re)^2 by rw [two_mul,Real.exp_add,pow_two],inv_mul_eq_div]
  intro z hz
  have su:=(sm z hz).2
  have sw:ContDiffAt ℝ ∞ W z:=by
    have e:ContDiff ℝ ∞ E:=Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)
    exact (contDiffAt_const.add (e.contDiffAt.mul (((parabolicD_smooth_infty su 0).pow 2).add
      ((parabolicD_smooth_infty su 1).pow 2)))).sqrt (pos z).ne'
  apply physical_log_equation_of_conormal_germs su (law z hz).1 (sw.differentiableAt (by simp)) sn
  · apply Eventually.of_forall
    intro w
    change W w*W w=1+E w*(p w^2+q w^2)
    rw [←pow_two]
    exact Real.sq_sqrt (pos w).le
  · filter_upwards [op.mem_nhds hz] with w hw
    change W w*fderiv ℝ (φ ∘ Y) w 1= -σ*fderiv ℝ u w I
    rw [identity];exact (law w hw).2.1
  · filter_upwards [op.mem_nhds hz] with w hw
    change W w*fderiv ℝ (φ ∘ Y) w I=σ*fderiv ℝ u w 1
    rw [identity];exact (law w hw).2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_log_minimal_equation_of_realized_sheet
