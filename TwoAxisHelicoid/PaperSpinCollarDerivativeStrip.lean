import TwoAxisHelicoid.PaperSpinUniformCollarStrip
import TwoAxisHelicoid.PaperSpinCollarTriangularDiffeomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped ContDiff
local notation "R2" => ℝ × ℝ

theorem spinCollar_x_deriv {f:R2→ℝ} (x r:ℝ) (df:DifferentiableAt ℝ f (x,r)):
    deriv (fun u:ℝ=>f (u,r)) x=fderiv ℝ f (x,r) (1,0):=by
  let g (u:ℝ):=(u,r)
  have dg:HasDerivAt g ((1:ℝ),(0:ℝ)) x:=(hasDerivAt_id' x).prodMk (hasDerivAt_const x r)
  exact (df.hasFDerivAt.comp_hasDerivAt (f:=g) x dg).deriv

theorem spinCollar_r_deriv {f:R2→ℝ} (x r:ℝ) (df:DifferentiableAt ℝ f (x,r)):
    deriv (fun u:ℝ=>f (x,u)) r=fderiv ℝ f (x,r) (0,1):=by
  let g (u:ℝ):=(x,u)
  have dg:HasDerivAt g ((0:ℝ),(1:ℝ)) r:=(hasDerivAt_const r x).prodMk (hasDerivAt_id' r)
  exact (df.hasFDerivAt.comp_hasDerivAt (f:=g) r dg).deriv

theorem spinCollar_trans_deriv {f:R2→ℝ} {e c:ℝ} {p:R2} (inside:|p.2|<e) (m:ℤ)
    (df:DifferentiableAt ℝ f (spinCylinderTranslate m p)) (eq:∀q:R2,|q.2|<e→f (spinCylinderTranslate m q)=f q+c) :
    fderiv ℝ f (spinCylinderTranslate m p)=fderiv ℝ f p:=by
  let T:=spinCylinderTranslate m
  have dT:HasFDerivAt T (ContinuousLinearMap.id ℝ R2) p:=by
    have hh:HasFDerivAt (fun q:R2=>q+((m:ℝ),(0:ℝ))) (ContinuousLinearMap.id ℝ R2) p:=(hasFDerivAt_id p).add_const _
    exact hh.congr_of_eventuallyEq (Eventually.of_forall (fun q=>Prod.ext rfl (add_zero _).symm))
  have dc:=df.hasFDerivAt.comp p dT
  have localEq:f ∘ T =ᶠ[𝓝 p] (fun q:R2=>f q+c):=(continuous_snd.abs.continuousAt.eventually_lt continuousAt_const inside).mono (fun q h=>eq q h)
  have result:=dc.congr_of_eventuallyEq localEq.symm
  simpa only [ContinuousLinearMap.comp_id,fderiv_add_const] using result.fderiv.symm

theorem spinCollar_positive_derivative_strip (f:R2→ℝ) {e:ℝ} (ep:0<e) (dir:R2) (c:ℤ→ℝ)
    (sf:∀p:R2,|p.2|<e→ContDiffAt ℝ ∞ f p) (shift:∀m:ℤ,∀p:R2,|p.2|<e→f (spinCylinderTranslate m p)=f p+c m)
    (positive:∀x:ℝ,0<fderiv ℝ f (x,0) dir):
    ∃a:ℝ,0<a ∧ a≤e ∧ ∀p:R2,|p.2|<a→0<fderiv ℝ f p dir:=by
  let P (p:R2):Prop:=|p.2|<e ∧ 0<fderiv ℝ f p dir
  have near (x:ℝ):∀ᶠ p in 𝓝 (x,(0:ℝ)),P p:=by
    have inside:|(0:ℝ)|<e:=by simpa using ep
    have cont:ContinuousAt (fun p:R2=>fderiv ℝ f p dir) (x,0):=
      ((ContinuousLinearMap.apply ℝ ℝ dir).continuous.continuousAt.comp ((sf _ inside).continuousAt_fderiv (by simp)))
    exact (continuous_snd.abs.continuousAt.eventually_lt continuousAt_const inside).and (continuousAt_const.eventually_lt cont (positive x))
  obtain ⟨b,bp,bh⟩:=spinCollar_uniform_strip near (fun m p h=>⟨h.1,by
    rw [spinCollar_trans_deriv h.1 m ((sf (spinCylinderTranslate m p) h.1).differentiableAt (by simp)) (shift m)]
    exact h.2⟩)
  exact ⟨min b e,lt_min bp ep,min_le_right _ _,fun p hp=>(bh p (hp.trans_le (min_le_left _ _))).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_positive_derivative_strip
