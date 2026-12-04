import TwoAxisHelicoid.PaperFiniteFCSPotentialMass
import TwoAxisHelicoid.PaperFCSJacobiTestTransfer

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology MeasureTheory Laplacian Metric
open scoped Topology ContDiff

private theorem finiteFcsIntegral {U:Set ℂ} (ou:IsOpen U) {g f:ℂ→ℝ}
    (cg:HasCompactSupport g) (sub:tsupport g⊆U) (cf:ContinuousOn f U)
    (off:∀ z,z∉tsupport g→f z=0):Integrable f := by
  have cont:Continuous f:=continuous_iff_continuousAt.mpr fun z=>by
    by_cases inside:z∈tsupport g
    · exact cf.continuousAt (ou.mem_nhds (sub inside))
    · exact continuousAt_const.congr_of_eventuallyEq (mem_of_superset ((isClosed_tsupport g).isOpen_compl.mem_nhds inside) (fun w hw=>off w hw))
  exact cont.integrable_of_hasCompactSupport (HasCompactSupport.intro cg off)

/-- The full surplus in the Fischer-Colbrie disk inequality remains in the transformed nonnegative potential. In particular the surplus can contain half of the physical Jacobi density. -/
theorem finite_fcs_retains_excess_potential {U:Set ℂ} (ou:IsOpen U) {h V W:ℂ→ℝ}
    (regular:∀ z∈U,AnalyticAt ℝ h z ∧ 0<h z) (cv:ContinuousOn V U) (cw:ContinuousOn W U)
    (cl:ContinuousOn (Δ (fun w=>Real.log (h w))) U)
    (order:∀ z∈U,-V z≤(Δ (fun w=>Real.log (h w))) z-W z)
    (stable:∀ v:ℂ→ℝ,ContDiff ℝ ∞ v→HasCompactSupport v→tsupport v⊆U→0≤∫ z,planeGradientSq v z-V z*(v z)^2)
    (g:ℂ→ℝ) (sg:ContDiff ℝ ∞ g) (cg:HasCompactSupport g) (sub:tsupport g⊆U):
    0≤∫ z,h z^2*planeGradientSq g z-(planeGradientSq h z+h z^2*W z)*(g z)^2 := by
  let v:=fun z=>h z*g z
  let L:=Δ (fun w=>Real.log (h w))
  let A:=fun z=>planeGradientSq v z+L z*(v z)^2
  let H:=fun z=>h z^2*planeGradientSq g z-(g z)^2*planeGradientSq h z
  let E:=fun z=>W z*(v z)^2
  have supp:tsupport v⊆tsupport g:=closure_minimal (fun z member=>by by_contra out;exact member (by simp [v,image_eq_zero_of_notMem_tsupport out])) (isClosed_tsupport g)
  have sv:ContDiff ℝ ∞ v:=by
    simpa only [v,smul_eq_mul,mul_comm] using DifferentialGeometry.Analysis.contDiff_cutoff_smul ou sg sub (fun z hz=>(regular z hz).1.contDiffAt.contDiffWithinAt)
  have intG(f:ℂ→ℝ)(sf:ContDiff ℝ ∞ f):Continuous (planeGradientSq f):=by
    have part (w:ℂ):Continuous (planePartial w f):=(sf.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((part 1).pow 2).add ((part I).pow 2)
  have ch:ContinuousOn h U:=fun z hz=>(regular z hz).1.continuousAt.continuousWithinAt
  have gh:ContinuousOn (planeGradientSq h) U:=fun z hz=>((((planePartial_analyticAt (regular z hz).1 1).continuousAt.pow 2).add ((planePartial_analyticAt (regular z hz).1 I).continuousAt.pow 2))).continuousWithinAt
  have iA:Integrable A:=finiteFcsIntegral ou cg sub ((intG v sv).continuousOn.add (cl.mul (sv.continuous.pow 2).continuousOn)) (fun z hz=>by
    have off:z∉tsupport v:=fun mem=>hz (supp mem)
    simp [A,planeGradientSq,planePartial,fderiv_of_notMem_tsupport ℝ off,image_eq_zero_of_notMem_tsupport off])
  have iH:Integrable H:=finiteFcsIntegral ou cg sub (((ch.pow 2).mul (intG g sg).continuousOn).sub ((sg.continuous.pow 2).continuousOn.mul gh)) (fun z hz=>by
    simp [H,planeGradientSq,planePartial,fderiv_of_notMem_tsupport ℝ hz,image_eq_zero_of_notMem_tsupport hz])
  have iE:Integrable E:=finiteFcsIntegral ou cg sub (cw.mul (sv.continuous.pow 2).continuousOn) (fun z hz=>by simp [E,v,image_eq_zero_of_notMem_tsupport hz])
  have comp:=fcs_transfer_smaller_potential_of_complex_tests ou cv (cl.sub cw) order stable sv (cg.of_isClosed_subset (isClosed_tsupport _) supp) (supp.trans sub)
  have bound:0≤∫ z,A z-E z:=by
    convert comp using 1
    apply integral_congr_ae
    exact .of_forall fun z=>by dsimp only [A,E,L,Pi.sub_apply];ring
  have iden:(∫ z,A z)=∫ z,H z:=fcs_ground_state_integral sg cg (fun z hz=>regular z (sub hz))
  rw [integral_sub iA iE,iden,←integral_sub iH iE] at bound
  convert bound using 1
  apply integral_congr_ae
  exact .of_forall fun z=>by dsimp only [H,E,v];ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_fcs_retains_excess_potential
