import TwoAxisHelicoid.PaperSpinSphereLogPolarCover
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff Manifold
local notation "R2" => ℝ × ℝ

def spinPolarDescend (f:R2→R2) (z:ℂ):ℂ:=if z=0 then 0 else spinLogPolarExp (f (spinLogPolarPrincipal z))

theorem spinPolarDescend_zero (f:R2→R2):spinPolarDescend f 0=0:=by simp [spinPolarDescend]

theorem spinPolarDescend_spec {f:R2→R2} (deck:∀k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p)) (p:R2):
    spinPolarDescend f (spinLogPolarExp p)=spinLogPolarExp (f p):=by
  have nz:spinLogPolarExp p≠0:=Complex.exp_ne_zero _
  rw [spinPolarDescend,ite_eq_right nz]
  obtain ⟨k,eq⟩:=(spinLogPolar_eq_iff (spinLogPolarPrincipal (spinLogPolarExp p)) p).mp (spinLogPolar_section nz)
  rw [eq,deck]
  exact (spinLogPolar_eq_iff _ _).mpr ⟨k,rfl⟩

theorem spinPolarDescend_inverse {f g:R2→R2}
    (df:∀k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p))
    (dg:∀k p,g (spinCylinderTranslate k p)=spinCylinderTranslate k (g p)) (inv:LeftInverse g f):LeftInverse (spinPolarDescend g) (spinPolarDescend f):=by
  intro z
  by_cases nz:z=0
  · subst z;rw [spinPolarDescend_zero,spinPolarDescend_zero]
  · rw [←spinLogPolar_section nz,spinPolarDescend_spec df,spinPolarDescend_spec dg,inv,spinLogPolar_section nz]

theorem spinPolarDescend_regular_nz {f:R2→R2} (df:∀k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p))
    (sf:ContDiff ℝ ∞ f) {z:ℂ} (nz:z≠0):ContDiffAt ℝ ∞ (spinPolarDescend f) z:=by
  have rg:=spinLogPolar_regular.contDiffAt.comp z (sf.contDiffAt.comp z (spinLogPolar_local_regular nz))
  apply rg.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds nz] with w hw
  exact ((congrArg (spinPolarDescend f) (spinLogPolar_local_section nz hw)).symm.trans (spinPolarDescend_spec df _))

theorem spinPolarDescend_fixed {f:R2→R2} {R:ℝ} (fixed:∀p:R2,R≤|p.2|→f p=p) {z:ℂ} (hz:z≠0)
    (far:R≤|Real.log ‖z‖|):spinPolarDescend f z=z:=by
  have e:f (spinLogPolarPrincipal z)=spinLogPolarPrincipal z:=fixed _ (by change R≤|(Complex.log z).re|;rw [Complex.log_re];exact far)
  rw [spinPolarDescend,ite_eq_right hz,e,spinLogPolar_section hz]

theorem spinPolarDescend_small {f:R2→R2} {R:ℝ} (fixed:∀p:R2,R≤|p.2|→f p=p) {z:ℂ} (sm:‖z‖≤Real.exp (-R)):
    spinPolarDescend f z=z:=by
  by_cases zero:z=0
  · subst z;exact spinPolarDescend_zero _
  · apply spinPolarDescend_fixed fixed zero
    have a:Real.log ‖z‖≤ -R:=(Real.log_le_log (norm_pos_iff.mpr zero) sm).trans_eq (Real.log_exp _)
    exact (by linarith : R≤ -Real.log ‖z‖).trans (neg_le_abs _)

theorem spinPolarDescend_large {f:R2→R2} {R:ℝ} (fixed:∀p:R2,R≤|p.2|→f p=p) {z:ℂ} (lg:Real.exp R≤‖z‖):
    spinPolarDescend f z=z:=by
  have nz:z≠0:=norm_pos_iff.mp ((Real.exp_pos _).trans_le lg)
  apply spinPolarDescend_fixed fixed nz
  exact ((Real.log_exp R) ▸ (Real.log_le_log (Real.exp_pos R) lg)).trans (le_abs_self _)

theorem spinPolarDescend_smooth {f:R2→R2} (df:∀k p,f (spinCylinderTranslate k p)=spinCylinderTranslate k (f p))
    (sf:ContDiff ℝ ∞ f) {R:ℝ} (fixed:∀p:R2,R≤|p.2|→f p=p):ContDiff ℝ ∞ (spinPolarDescend f):=by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases zero:z=0
  · subst z
    apply (contDiffAt_id (𝕜:=ℝ) (n:=∞)).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) (Real.exp_pos (-R))] with z hz
    exact spinPolarDescend_small fixed (le_of_lt (by simpa only [mem_ball,dist_zero_right] using hz))
  · exact spinPolarDescend_regular_nz df sf zero

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPolarDescend_inverse
#print axioms TwoAxisHelicoid.Paper.spinPolarDescend_smooth
