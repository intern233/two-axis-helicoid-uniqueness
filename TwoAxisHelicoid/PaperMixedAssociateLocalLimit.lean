import TwoAxisHelicoid.PaperAssociateHeightLevelCrossing
import TwoAxisHelicoid.C1SubmersionPersistence
import TwoAxisHelicoid.C1DifferenceLimits

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology ContDiff

/-- The transverse crossing is stable under actual locally uniform derivative
convergence of a sequence of measured physical zero traces. No joint family
parameter or dependence of the surface on a real parameter is required. -/
theorem mixed_associate_limit_has_double_points {ι : Type*} {l : Filter ι} {k : ℝ}
    (hk : k≠0) (F : ι → ℝ → ℝ×ℝ) {U : Set ℝ} (uo : IsOpen U)
    (interval : Ioo (-(2*Real.pi)) (2*Real.pi) ⊆ U)
    (diff : ∀ i t,t∈U → DifferentiableAt ℝ (F i) t)
    (val : ∀ t∈U,Tendsto (fun i => F i t) l (𝓝 (associatePlanarZero k t)))
    (der : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (F i)) (fderiv ℝ (associatePlanarZero k)) l U) :
    ∀ᶠ i in l, ∃ p∈U,∃ q∈U,p≠q ∧ F i p=F i q := by
  let C := associatePlanarZero k
  obtain ⟨r,rp,rt,hit,cross⟩ := associate_planar_zero_transverse_crossing hk
  have ru : r∈U := interval ⟨by linarith [Real.pi_pos],rt⟩
  have nu : -r∈U := interval ⟨by linarith,by linarith [Real.pi_pos]⟩
  have sm : ContDiff ℝ 1 C := by
    have kt : ContDiff ℝ 1 (fun t : ℝ => k*t) := contDiff_const.mul contDiff_id
    have sh := Real.contDiff_sinh.comp kt
    have ch := Real.contDiff_cosh.comp kt
    exact ((Real.contDiff_cos.mul ch).sub ((contDiff_const.mul Real.contDiff_sin).mul sh)).prodMk
      ((Real.contDiff_sin.mul ch).add ((contDiff_const.mul Real.contDiff_cos).mul sh))
  let D := fun z : ℝ×ℝ => C z.1-C z.2
  let G := fun i (z : ℝ×ℝ) => F i z.1-F i z.2
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have dx := ((sm.differentiable one_ne_zero r).hasFDerivAt.comp (r,-r) P.hasFDerivAt).sub
    ((sm.differentiable one_ne_zero (-r)).hasFDerivAt.comp (r,-r) Q.hasFDerivAt)
  have onto : Surjective (fderiv ℝ D (r,-r)) := by
    rw [show fderiv ℝ D (r,-r)= _ from dx.fderiv]
    intro y
    obtain ⟨u,v,e⟩ := cross y
    exact ⟨(u,v),e⟩
  have near : {z : ℝ×ℝ | z∈U×ˢU ∧ z.1≠z.2}∈𝓝 (r,-r) :=
    Filter.inter_mem ((uo.prod uo).mem_nhds ⟨ru,nu⟩)
      ((continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).mp (by linarith : r≠ -r))
  have ds : ContDiffAt ℝ 1 D (r,-r) :=
    (sm.contDiffAt.comp (r,-r) contDiffAt_fst).sub (sm.contDiffAt.comp (r,-r) contDiffAt_snd)
  have converge := locally_uniform_derivative_difference
    (fun t (_ : t∈U) => sm.differentiable one_ne_zero t)
    (fun t (_ : t∈U) => sm.differentiable one_ne_zero t) diff diff der der
  have pers := c1_submersion_value_persists (U:=U×ˢU) (g:=G) (uo.prod uo) ⟨ru,nu⟩ near
    ds onto (Eventually.of_forall (fun i x hx =>
      ((diff i x.1 hx.1).comp x differentiableAt_fst).sub ((diff i x.2 hx.2).comp x differentiableAt_snd)))
    ((val r ru).sub (val (-r) nu)) converge
  filter_upwards [pers] with i hi
  obtain ⟨⟨p,q⟩,⟨⟨pu,qu⟩,ne⟩,eq⟩ := hi
  exact ⟨p,pu,q,qu,ne,sub_eq_zero.mp (eq.trans (sub_eq_zero.mpr hit))⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.mixed_associate_limit_has_double_points
