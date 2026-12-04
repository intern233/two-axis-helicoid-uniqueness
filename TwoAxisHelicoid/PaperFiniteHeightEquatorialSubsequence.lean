import TwoAxisHelicoid.PaperLargePlanarDisksAtEquatorialRows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- At fixed primary height the secondary center and the radially normalized position
have the same equatorial subsequential limits. -/
theorem finite_height_has_equatorial_subsequence {n:E3} (unit:‖n‖=1) {Z:ℕ→E3} {c:ℝ}
    (high:Tendsto (fun i=>‖Z i‖) atTop atTop) (positive:∀i,0<‖Z i‖)
    (level:∀i,inner ℝ (Z i) n=c):
    (∀ᶠ i in atTop,‖Z i‖/2<‖centralHeightPlaneBase n (Z i)‖) ∧
      ∃e:E3,‖e‖=1 ∧ inner ℝ e n=0 ∧ ∃φ:ℕ→ℕ,StrictMono φ ∧
        Tendsto (fun i=>‖Z (φ i)‖⁻¹ • Z (φ i)) atTop (𝓝 e) ∧
        Tendsto (fun i=>‖Z (φ i)‖⁻¹ • centralHeightPlaneBase n (Z (φ i))) atTop (𝓝 e):=by
  let U:=fun i=>‖Z i‖⁻¹ • Z i
  have inS(i):U i∈sphere (0:E3) 1:=by
    apply mem_sphere_zero_iff_norm.mpr
    dsimp [U];rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (positive i).le),inv_mul_cancel₀ (positive i).ne']
  obtain ⟨e,es,φ,inc,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq inS
  have inv:Tendsto (fun i=>‖Z (φ i)‖⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (high.comp inc.tendsto_atTop)
  have small:Tendsto (fun i=>‖Z (φ i)‖⁻¹*c) atTop (𝓝 0):=by simpa only [zero_mul] using inv.mul_const c
  have eq(i):inner ℝ (U (φ i)) n=‖Z (φ i)‖⁻¹*c:=by dsimp [U];rw [real_inner_smul_left,level]
  have orth:inner ℝ e n=0:=tendsto_nhds_unique (cv.inner (tendsto_const_nhds (x:=n))) (show Tendsto (fun i=>inner ℝ (U (φ i)) n) atTop (𝓝 0) by simpa only [eq] using small)
  refine ⟨?_,e,mem_sphere_zero_iff_norm.mp es,orth,φ,inc,cv,?_⟩
  · filter_upwards [high.eventually_gt_atTop (2*|c|)] with i hi
    have d:=centralHeightPlaneBase_distance unit (Z i)
    rw [level] at d
    have tri:=norm_le_norm_add_norm_sub (centralHeightPlaneBase n (Z i)) (Z i)
    rw [←dist_eq_norm,dist_comm (centralHeightPlaneBase n (Z i))] at tri
    linarith only [d,tri,hi]
  · have corr:Tendsto (fun i=>(‖Z (φ i)‖⁻¹*c) • n) atTop (𝓝 0):=by simpa only [zero_smul] using small.smul_const n
    have sum:=cv.sub corr
    simpa only [Function.comp_apply,U,centralHeightPlaneBase,level,smul_sub,smul_smul,sub_zero] using sum
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_height_has_equatorial_subsequence
