import TwoAxisHelicoid.PaperSpinBeltramiFamilySmoothGerm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff

def spinPlaneFamilyAtScale (μ : ℝ × ℂ → ℂ) (r : ℝ) (v : SpinTorusFamilyInput) : ℂ :=
  μ (v.1, (r:ℂ)*spinAngleProjection v.2)

theorem spinPlaneFamilyAtScale_smooth {μ : ℝ × ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) (r : ℝ) :
    ContDiff ℝ ∞ (spinPlaneFamilyAtScale μ r) :=
  hμ.comp (contDiff_fst.prodMk (contDiff_const.mul (spinAngleProjection_smooth.comp contDiff_snd)))

theorem spinSmoothFamilyCoefficients_of_equal_fiber {F G : SpinTorusFamilyInput → ℂ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {p q : ℝ}
    (h : ∀ x : SpinWienerTorus, F (p,spinTorusAngles x) = G (q,spinTorusAngles x)) :
    spinSmoothFamilyCoefficients hF p = spinSmoothFamilyCoefficients hG q := by
  have hf : spinTorusRestrict hF.continuous p = spinTorusRestrict hG.continuous q := by ext x; exact h x
  apply Subtype.ext
  funext k
  change spinSmoothFamilyCoefficients hF p k = spinSmoothFamilyCoefficients hG q k
  rw [spinSmoothFamilyCoefficients_apply,spinSmoothFamilyCoefficients_apply,hf]

theorem spinSmoothFamily_exists_small_scale {μ : ℝ × ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) {p : ℝ}
    (hz : μ (p,0)=0) :
    ∃ r : ℝ, 0<r ∧ ‖spinSmoothFamilyCoefficients (spinPlaneFamilyAtScale_smooth hμ r) p‖ < 1/8 := by
  let G : SpinTorusFamilyInput → ℂ := fun v => μ (p,(v.1:ℂ)*spinAngleProjection v.2)
  have hG : ContDiff ℝ ∞ G :=
    hμ.comp (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (spinAngleProjection_smooth.comp contDiff_snd)))
  have h0 : spinSmoothFamilyCoefficients hG 0 = 0 := spinSmoothFamilyCoefficients_zero hG (fun x => by simpa only [G,Complex.ofReal_zero,zero_mul] using hz)
  have hnear : ∀ᶠ r in 𝓝 (0:ℝ), ‖spinSmoothFamilyCoefficients hG r‖ < (1:ℝ)/8 := by
    apply (spinSmoothFamilyCoefficients_continuous hG).norm.continuousAt.eventually_lt continuousAt_const
    rw [h0,norm_zero]
    norm_num
  obtain ⟨δ,hδ,hδr⟩ := Metric.mem_nhds_iff.mp hnear
  let r := δ/2
  have hr : 0<r := half_pos hδ
  have hrδ : r∈Metric.ball (0:ℝ) δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]; exact half_lt_self hδ
  refine ⟨r,hr,?_⟩
  rw [spinSmoothFamilyCoefficients_of_equal_fiber (spinPlaneFamilyAtScale_smooth hμ r) hG (p:=p) (q:=r) (fun _=>rfl)]
  exact hδr hrδ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSmoothFamily_exists_small_scale
