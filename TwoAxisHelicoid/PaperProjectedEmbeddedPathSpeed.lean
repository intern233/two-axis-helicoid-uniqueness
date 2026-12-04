import TwoAxisHelicoid.PaperEmbeddedDiskSmoothPhysicalLift
import TwoAxisHelicoid.PaperConformalLeafProjectionNorm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- At a point where the projection controls the tangent norm, every
continuous curve in an embedded disk having smooth projection is
itself smooth, with its speed controlled by the projected speed. -/
theorem embedded_disk_projected_path_speed (Z:ℂ→E3)(γ:ℝ→E3)(P:E3→L[ℝ]ℂ)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧ Injective (fderiv ℝ Z z))
    (cy:Continuous γ)(mem:∀t,γ t∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    {t D:ℝ}(proj:ContDiffAt ℝ ∞ (P ∘ γ) t)
    (bound:∀z∈complexUnitDisk,Z z=γ t→∀v:ℂ,
       ‖fderiv ℝ Z z v‖≤D*‖P (fderiv ℝ Z z v)‖):
    ContDiffAt ℝ ∞ γ t ∧ ‖deriv γ t‖≤D*‖deriv (P ∘ γ) t‖:=by
  classical
  let X:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let f(v:ℝ):=invFun X (γ v)
  have eq(v:ℝ):X (f v)=γ v:=invFun_eq (mem v)
  have cf:Continuous f:=emb.continuous_iff.mpr (show Continuous (X ∘ f) from (funext eq:X ∘ f=γ) ▸ cy)
  let G(v:ℝ):ℂ:=(f v:ℂ)
  have cg:Continuous G:=continuous_subtype_val.comp cf
  have hz:G t∈complexUnitDisk:=(f t).property
  have eg:Z ∘ G=γ:=funext eq
  have xs:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) (G t):=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo _ hz).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have sz:ContDiffAt ℝ ∞ Z (G t):=by
    convert coordinateToEuclidean.contDiff.contDiffAt.comp (G t) xs using 1
    exact (funext (fun w=>surfaceEuclidean_toCartesian (Z w))).symm
  let B:=fderiv ℝ Z (G t)
  have dz:HasFDerivAt Z B (G t):=(sz.differentiableAt (by simp)).hasFDerivAt
  have dp:HasFDerivAt (P ∘ Z) (P.comp B) (G t):=P.hasFDerivAt.comp _ dz
  have bt:=bound _ hz (eq t)
  have inj:Injective (fderiv ℝ (P ∘ Z) (G t)):=by
    rw [dp.fderiv]
    apply (P.comp B).ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have zer:P (B v)=0:=hv
    have bd:=bt v
    change ‖B v‖≤D*‖P (B v)‖ at bd
    rw [zer,norm_zero,mul_zero] at bd
    exact (geo _ hz).2 ((norm_le_zero_iff.mp bd).trans B.map_zero.symm)
  have smooth:ContDiffAt ℝ ∞ G t:=contDiffAt_of_comp_immersion (P.contDiff.contDiffAt.comp _ sz) inj cg.continuousAt
    (show ContDiffAt ℝ ∞ ((P ∘ Z) ∘ G) t from (show (P ∘ Z) ∘ G=P ∘ γ from congrArg (fun h=>P ∘ h) eg) ▸ proj)
  have gd:HasDerivAt G (deriv G t) t:=(smooth.differentiableAt (by simp)).hasDerivAt
  have yd:HasDerivAt γ (B (deriv G t)) t:=eg ▸ dz.comp_hasDerivAt t gd
  exact ⟨eg ▸ sz.comp t smooth,by rw [yd.deriv,(P.hasFDerivAt.comp_hasDerivAt t yd).deriv];exact bt _⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_disk_projected_path_speed
