import TwoAxisHelicoid.EmbeddedWeightedHeightFrequency
import TwoAxisHelicoid.PhysicalHeightStripCollar
import TwoAxisHelicoid.EssentialLoopIntegerFactor

namespace TwoAxisHelicoid
open Complex Set Filter Metric Bornology Topology
open scoped Topology ContDiff

/-- A proper embedded measured Weierstrass end in its true height
coordinate has no integer Gauss winding. The transverse cylinder and
the closed logarithm of the physical horizontal tangent are derived
from the spatial immersion and its two analytic tails. -/
theorem embedded_height_winding_zero {Y : ℂ → Fin 3 → ℝ} {R h : ℝ}
    (inj : InjOn Y {w : ℂ | R<‖w‖})
    (properEnd : Tendsto (fun w => ‖Y w‖) (cobounded ℂ) atTop)
    (height : ∀ᶠ w in cobounded ℂ, Y w 2=h+w.re)
    (regular : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ 2 Y w ∧ Function.Injective (fderiv ℝ Y w) ∧
      ComplexNull (immersionComplexCoefficient Y w) ∧ immersionComplexCoefficient Y w 2≠0)
    (m : ℤ) {c : ℂ} (cn : c≠0) {B : ℂ → ℂ} (ba : AnalyticAt ℂ B 0) (bn : B 0≠0)
    (measured : ∀ᶠ w in cobounded ℂ, let g := w^m*exp (c*w)*B w⁻¹
      immersionGaussMap Y w=g ∧ HasFDerivAt Y (nullRealDerivative (weierstrassTriple g 1)) w) :
    m=0 := by
  let g (w : ℂ) := w^m*exp (c*w)*B w⁻¹
  have d : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y (nullRealDerivative (weierstrassTriple (g w) 1)) w :=
    measured.mono fun _ z => z.2
  have frequency := embedded_weighted_height_frequency inj properEnd height m ba bn d
  obtain ⟨F,af,expF⟩ := analytic_unit_log_near_zero ba bn
  have ex : ∀ᶠ w in cobounded ℂ, ContinuousAt F w⁻¹ ∧ exp (F w⁻¹)=B w⁻¹ :=
    tendsto_inv₀_cobounded.eventually ((af.eventually_analyticAt.mono fun _ a => a.continuousAt).and expF)
  obtain ⟨N,_,far⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).eventually_iff.mp
    (regular.and (height.and (measured.and ex)))
  let r := max (max R N) 1
  let U := {w : ℂ | r<‖w‖}
  have rpos : 0<r := zero_lt_one.trans_le (le_max_right _ _)
  have inside (w : ℂ) (hw : w∈U) : w∉closedBall (0:ℂ) N :=
    fun e => (not_lt_of_ge (mem_closedBall_zero_iff.mp e)) (((le_max_right R N).trans (le_max_left _ _)).trans_lt hw)
  have info (w : ℂ) (hw : w∈U) := far (inside w hw)
  have cy : ContinuousOn Y U := fun w hw => (info w hw).1.1.continuousAt.continuousWithinAt
  have hbig : r<r+1 := lt_add_of_pos_right _ zero_lt_one
  have hpos : 0<r+1 := rpos.trans hbig
  obtain ⟨levels⟩ := physical_strip_radius_levels hbig hpos cy m frequency cn ba.continuousAt bn d r
  obtain ⟨A⟩ := physical_height_strip_collar_of_levels hpos hbig levels
    (fun w hw => (info w hw).2.1) (fun w hw => by
      have a := info w hw
      exact ⟨a.1.2.2.1,a.1.2.2.2,by rw [a.2.2.1.1]; exact a.2.2.1.2⟩)
  have sub : U⊆{w : ℂ | R<‖w‖} := fun w hw => ((le_max_left R N).trans (le_max_left _ _)).trans_lt hw
  obtain ⟨p,closed,within,essential,T,tan,loopT⟩ := A.peripheral_log (inj.mono sub) (fun w hw => (info w hw).1)
  have non (s : unitInterval) : p s≠0 := norm_pos_iff.mp (rpos.trans (within s))
  have inv : Continuous (fun s => (p s)⁻¹) := p.continuous.inv₀ non
  let H : C(unitInterval,ℂ) := ⟨fun s => c*p s+F (p s)⁻¹,(continuous_const.mul p.continuous).add
    (continuous_iff_continuousAt.mpr fun s => (info _ (within s)).2.2.2.1.comp_of_eq inv.continuousAt rfl)⟩
  have factor (s : unitInterval) : immersionGaussMap Y (p s)=(p s)^m*exp (H s) := by
    have a := info _ (within s)
    rw [a.2.2.1.1]
    change (p s)^m*exp (c*p s)*B (p s)⁻¹=(p s)^m*exp (c*p s+F (p s)⁻¹)
    rw [exp_add,a.2.2.2.2,mul_assoc]
  have cg : Continuous (fun s => immersionGaussMap Y (p s)) :=
    ((p.continuous.zpow₀ m (fun s => Or.inl (non s))).mul (continuous_exp.comp H.continuous)).congr
      (fun s => (factor s).symm)
  obtain ⟨v,logv,fixed⟩ := gauss_log_of_horizontal_direction_log p closed
    (fun s => (info _ (within s)).1.1.differentiableAt (by norm_num))
    (fun s => (info _ (within s)).1.2.2.1) (fun s => (info _ (within s)).1.2.2.2) cg T tan loopT
  exact essential_loop_integer_factor p non essential m H v (by change c*p 1+F (p 1)⁻¹=c*p 0+F (p 0)⁻¹; rw [closed])
    fixed (fun s => (logv s).trans (factor s))

end TwoAxisHelicoid
