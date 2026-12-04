import TwoAxisHelicoid.PaperSpinAnnulusLiftDiffeomorphism
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff Manifold NNReal
local notation "Rp" => 𝓘(ℝ,ℂ)

/-- A smooth displacement with derivative bounded by 1/2 gives a genuine
global smooth diffeomorphism of the plane; no properness or inverse map is
additional input. -/
def spinSmallDisplacement (g:ℂ→ℂ) (smooth:ContDiff ℝ ∞ g)
    (bound:∀ x,‖fderiv ℝ g x‖≤1/2):ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ := by
  let f:=fun x:ℂ=>x+g x
  let c:ℝ≥0:=1/2
  have cv:(c:ℝ)=1/2:=by norm_num [c]
  have lip:LipschitzWith c g:=lipschitzWith_of_nnnorm_fderiv_le (smooth.differentiable (by simp))
    (fun x=>show ‖fderiv ℝ g x‖≤(c:ℝ) from cv ▸ bound x)
  let I:=ContinuousLinearEquiv.refl ℝ ℂ
  have app:ApproximatesLinearOn f (I:ℂ→L[ℝ]ℂ) univ c:=by
    intro x _ y _
    have e:f x-f y-I (x-y)=g x-g y:=by dsimp [f,I];abel
    change ‖f x-f y-I (x-y)‖≤(c:ℝ)*‖x-y‖
    rw [e]
    simpa [dist_eq_norm] using lip.dist_le_mul x y
  have lim:Subsingleton ℂ ∨ c<‖(I.symm:ℂ→L[ℝ]ℂ)‖₊⁻¹:=by right;norm_num [c,I]
  let H:=app.toHomeomorph f lim
  have sf:ContDiff ℝ ∞ f:=contDiff_id.add smooth
  refine ⟨H.toEquiv,sf.contMDiff,?_⟩
  apply ContDiff.contMDiff
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let x:=H.symm y
  have hx:f x=y:=H.apply_symm_apply y
  let D:=fderiv ℝ g x
  let L:=ContinuousLinearMap.id ℝ ℂ+D
  have der:HasFDerivAt f L x:=(hasFDerivAt_id x).add ((smooth.differentiable (by simp) x).hasFDerivAt)
  have inj:Injective L:=by
    apply (injective_iff_map_eq_zero L).mpr
    intro v zero
    change v+D v=0 at zero
    have eq:D v= -v:=by rw [eq_neg_iff_add_eq_zero,add_comm,zero]
    have est:=D.le_opNorm v
    rw [eq,norm_neg] at est
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [mul_le_mul_of_nonneg_right (bound x) (norm_nonneg v)]) (norm_nonneg v))
  have bj:Bijective L:=⟨inj,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp inj⟩
  let T:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective L.toLinearMap bj).toContinuousLinearEquiv
  have df:HasFDerivAt f (T : ℂ→L[ℝ]ℂ) x:=der
  have cf:ContDiffAt ℝ ∞ f x:=sf.contDiffAt
  let d:=cf.toOpenPartialHomeomorph f df (by simp)
  have op:f x∈d.target:=cf.image_mem_toOpenPartialHomeomorph_target df (by simp)
  rw [←hx]
  apply (cf.to_localInverse df (by simp)).congr_of_eventuallyEq
  filter_upwards [d.open_target.mem_nhds op] with v hv
  apply H.injective
  exact (H.apply_symm_apply v).trans (d.right_inv hv).symm

theorem spinSmallDisplacement_apply (g:ℂ→ℂ) (smooth:ContDiff ℝ ∞ g)
    (bound:∀ x,‖fderiv ℝ g x‖≤1/2) (x:ℂ):spinSmallDisplacement g smooth bound x=x+g x:=rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSmallDisplacement
