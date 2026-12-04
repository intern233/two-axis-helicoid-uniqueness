import TwoAxisHelicoid.PaperSpinCenteredSphereDisks
import Mathlib.Analysis.Complex.OperatorNorm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Complex
open scoped Manifold ContDiff ComplexConjugate
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinPlaneConjugate : ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ:=Complex.conjCLE.toDiffeomorph

theorem spinSmoothChart_det_ne_zero (c:PartialDiffeomorph Rp Rp Y ℂ ∞) {z:ℂ} (hz:z∈c.target):
    LinearMap.det (mfderiv Rp Rp c.symm z).toLinearMap≠0:=by
  let L:ℂ≃L[ℝ]ℂ:=(c.symm.isLocalDiffeomorphAt _ _ _ hz).mfderivToContinuousLinearEquiv (by simp)
  change LinearMap.det L.toLinearEquiv.toLinearMap≠0
  exact L.toLinearEquiv.isUnit_det'.ne_zero

theorem spinSmoothChart_conjugate_det (c:PartialDiffeomorph Rp Rp Y ℂ ∞) (hz:(0:ℂ)∈c.target):
    LinearMap.det (mfderiv Rp Rp (c.trans spinPlaneConjugate.toPartialDiffeomorph).symm (0:ℂ)).toLinearMap=
      -LinearMap.det (mfderiv Rp Rp c.symm (0:ℂ)).toLinearMap:=by
  let h:ℂ→ℂ:=Complex.conjCLE
  have c0:h 0=0:=map_zero _
  have cc:ContMDiffAt Rp Rp ∞ c.symm (h 0):=by rw [c0];exact (c.symm.contMDiffOn_toFun _ hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hf:HasFDerivAt h Complex.conjCLE.toContinuousLinearMap (0:ℂ):=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  let L (z:ℂ):ℂ→L[ℝ]ℂ:=mfderiv Rp Rp c.symm z
  let J:ℂ→L[ℝ]ℂ:=Complex.conjCLE.toContinuousLinearMap
  let D:ℂ→L[ℝ]ℂ:=mfderiv Rp Rp (c.symm ∘ h) 0
  have hj:(show ℂ→L[ℝ]ℂ from mfderiv Rp Rp h 0)=J:=by rw [mfderiv_eq_fderiv,hf.fderiv];ext w;rfl
  have eq:D.toLinearMap=(L 0).toLinearMap.comp J.toLinearMap:=by
    ext w
    have q:=mfderiv_comp_apply (0:ℂ) (cc.mdifferentiableAt (by simp)) hf.differentiableAt.mdifferentiableAt w
    change D w=L (h 0) ((show ℂ→L[ℝ]ℂ from mfderiv Rp Rp h 0) w) at q
    rw [c0,hj] at q
    exact q
  change LinearMap.det D.toLinearMap= -LinearMap.det (L 0).toLinearMap
  have det:LinearMap.det J.toLinearMap= -1:=Complex.det_conjLIE
  rw [eq,LinearMap.det_comp,det,mul_neg_one]

theorem spinDisk_orientation_choice (c:PartialDiffeomorph Rp Rp Y ℂ ∞) {r:ℝ} (rp:0<r) (dom:closedBall (0:ℂ) r⊆c.target):
    ∃ (D:SpinParamDisk Y), D.radius=r ∧ ((D.chart.symm:ℂ→Y)=c.symm ∨ (D.chart.symm:ℂ→Y)=c.symm ∘ conj) ∧ ∀U:Set ℂ, (∀z:ℂ,conj z∈U ↔ z∈U)→D.chart.symm '' U=c.symm '' U:=by
  have hz:(0:ℂ)∈c.target:=dom (mem_closedBall_self rp.le)
  by_cases pos:0<LinearMap.det (mfderiv Rp Rp c.symm (0:ℂ)).toLinearMap
  · exact ⟨⟨c,r,rp,dom,pos⟩,rfl,Or.inl rfl,fun _ _=>rfl⟩
  · let e:=c.trans spinPlaneConjugate.toPartialDiffeomorph
    have dn:0<LinearMap.det (mfderiv Rp Rp e.symm (0:ℂ)).toLinearMap:=by
      rw [spinSmoothChart_conjugate_det c hz]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt pos) (spinSmoothChart_det_ne_zero c hz))
    have de:closedBall (0:ℂ) r⊆e.target:=by
      intro z m
      refine ⟨trivial,dom ?_⟩
      change conj z∈closedBall (0:ℂ) r
      simpa only [mem_closedBall,dist_zero_right,norm_conj] using m
    refine ⟨⟨e,r,rp,de,dn⟩,rfl,Or.inr rfl,?_⟩
    intro U inv
    ext y
    constructor
    · rintro ⟨z,m,rfl⟩
      exact ⟨conj z,(inv z).mpr m,rfl⟩
    · rintro ⟨z,m,rfl⟩
      refine ⟨conj z,(inv z).mpr m,?_⟩
      change c.symm (conj (conj z))=c.symm z
      rw [conj_conj]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDisk_orientation_choice
