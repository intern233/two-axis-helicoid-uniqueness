import TwoAxisHelicoid.PaperSpinCircleGermLift
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinUnitCircleGerm
open Set Function Filter Topology Metric Complex
open scoped ContDiff Manifold
local notation "R2" => ℝ × ℝ
variable (E:SpinUnitCircleGerm) (F:ℝ→ℝ)

theorem lift_regularity (cf:Continuous F) {p:R2} (inside:E.liftDomain F p):ContDiffAt ℝ ∞ (E.lift F) p:=by
  let H:=E.lift F
  let x:=spinLogPolarExp p
  have cp:=E.lift_continuousAt F cf inside
  have ep:spinLogPolarExp (H p)=E.coord x:=E.lift_projects F inside
  have localR:ContDiffAt ℝ ∞ (spinLogPolarAt (H p)) (E.coord x):=ep ▸ spinLogPolarAt_smooth (H p)
  have phys:ContDiffAt ℝ ∞ (E.coord:ℂ→ℂ) x:=((E.coord.contMDiffOn_toFun _ inside.1).contMDiffAt
    (E.coord.open_source.mem_nhds inside.1)).contDiffAt
  apply (localR.comp p (phys.comp p spinLogPolar_regular.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [E.liftDomain_eventually F cf inside,cp (spinLogPolarAt_left (H p))] with q h eq
  change spinLogPolarAt (H p) (spinLogPolarExp (H q))=H q at eq
  change H q=spinLogPolarAt (H p) (E.coord (spinLogPolarExp q))
  rw [←E.lift_projects F h];exact eq.symm

theorem lift_injective_derivative (cf:Continuous F) {p:R2} (inside:E.liftDomain F p):
    Injective (fderiv ℝ (E.lift F) p):=by
  let H:=E.lift F
  let x:=spinLogPolarExp p
  let y:=E.coord x
  let L:=fun q:R2=>spinLogPolarAt p (E.coord.symm (spinLogPolarExp q))
  have hx:x∈E.coord.source:=inside.1
  have hy:y∈E.coord.target:=E.coord.map_source hx
  have ep:spinLogPolarExp (H p)=y:=E.lift_projects F inside
  have rv:ContDiffAt ℝ ∞ (E.coord.symm:ℂ→ℂ) y:=((E.coord.symm.contMDiffOn_toFun _ hy).contMDiffAt (E.coord.open_target.mem_nhds hy)).contDiffAt
  have rv':ContDiffAt ℝ ∞ (E.coord.symm:ℂ→ℂ) (spinLogPolarExp (H p)):=ep ▸ rv
  have back:E.coord.symm (spinLogPolarExp (H p))=x:=ep.trans (rfl : y=E.coord x) ▸ E.coord.left_inv hx
  have cl:ContDiffAt ℝ ∞ L (H p):=((show ContDiffAt ℝ ∞ (spinLogPolarAt p) (E.coord.symm (spinLogPolarExp (H p))) from back ▸ spinLogPolarAt_smooth p).comp (H p) (f:=fun q=>E.coord.symm (spinLogPolarExp q)) (rv'.comp (H p) (f:=spinLogPolarExp) spinLogPolar_regular.contDiffAt))
  have eq:(L ∘ H)=ᶠ[𝓝 p] id:=by
    filter_upwards [E.liftDomain_eventually F cf inside,spinLogPolarAt_left p] with q ok sectionEq
    change spinLogPolarAt p (E.coord.symm (spinLogPolarExp (E.lift F q)))=q
    rw [E.lift_projects F ok];exact (congrArg (spinLogPolarAt p) (E.coord.left_inv ok.1)).trans sectionEq
  have chain:=fderiv_comp p (cl.differentiableAt (by simp)) ((E.lift_regularity F cf inside).differentiableAt (by simp))
  rw [eq.fderiv_eq,fderiv_id] at chain
  intro a b ab
  have w:=congrArg (fun v=>fderiv ℝ L (H p) v) ab
  calc a=(fderiv ℝ L (H p)).comp (fderiv ℝ H p) a:=congrArg (fun (T:R2→L[ℝ]R2)=>T a) chain
       _=(fderiv ℝ L (H p)).comp (fderiv ℝ H p) b:=w
       _=b:=congrArg (fun (T:R2→L[ℝ]R2)=>T b) chain.symm

end TwoAxisHelicoid.Paper.SpinUnitCircleGerm
#print axioms TwoAxisHelicoid.Paper.SpinUnitCircleGerm.lift_regularity
#print axioms TwoAxisHelicoid.Paper.SpinUnitCircleGerm.lift_injective_derivative
