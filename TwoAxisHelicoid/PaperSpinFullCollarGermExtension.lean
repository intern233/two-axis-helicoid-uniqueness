import TwoAxisHelicoid.PaperSpinCollarAngularExtension
import TwoAxisHelicoid.PaperSpinCollarRadialExtension
import TwoAxisHelicoid.PaperSpinCollarNormalDerivative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "R2" => ℝ × ℝ
local notation "I2" => 𝓘(ℝ,R2)

/-- Exact realization of an arbitrary side-preserving oriented smooth annular germ.
The global diffeomorphism and its inverse descend through integer angular translates. -/
theorem spinCollar_extend_positive_germ (H:R2→R2) {e:ℝ} (ep:0<e)
    (smooth:∀p:R2,|p.2|<e→ContDiffAt ℝ ∞ H p)
    (deck:∀m:ℤ,∀p:R2,|p.2|<e→H (spinCylinderTranslate m p)=spinCylinderTranslate m (H p))
    (zero:∀x:ℝ,(H (x,0)).2=0)
    (angular:∀x:ℝ,0<deriv (fun y:ℝ=>(H (y,0)).1) x)
    (normal:∀x:ℝ,0<deriv (fun r:ℝ=>(H (x,r)).2) 0):
    ∃(δ:ℝ),0<δ ∧ ∃(K:R2 ≃ₘ^∞⟮I2,I2⟯ R2),
      (∀m p,K (spinCylinderTranslate m p)=spinCylinderTranslate m (K p)) ∧
      (∀p:R2,|p.2|≤δ→K p=H p) ∧ (∀p:R2,e≤|p.2|→K p=p) := by
  let f (p:R2):=(H p).1
  let g (p:R2):=(H p).2
  have s0:|(0:ℝ)|<e:=by simpa using ep
  have sf (p:R2) (hp:|p.2|<e):ContDiffAt ℝ ∞ f p:=contDiffAt_fst.comp p (smooth p hp)
  have sg (p:R2) (hp:|p.2|<e):ContDiffAt ℝ ∞ g p:=contDiffAt_snd.comp p (smooth p hp)
  have fdeck (m:ℤ) (p:R2) (hp:|p.2|<e):f (spinCylinderTranslate m p)=f p+m:=congrArg Prod.fst (deck m p hp)
  have gdeck (m:ℤ) (p:R2) (hp:|p.2|<e):g (spinCylinderTranslate m p)=g p:=by change (H (spinCylinderTranslate m p)).2=(H p).2;rw [deck m p hp];rfl
  have fpos (x:ℝ):0<fderiv ℝ f (x,0) (1,0):=by rw [←spinCollar_x_deriv _ _ ((sf _ s0).differentiableAt (by simp))];exact angular x
  obtain ⟨a,ap,ae,good⟩:=spinCollar_positive_derivative_strip f ep (1,0) (fun m=>(m:ℝ)) sf fdeck fpos
  obtain ⟨A,ha,da,nearA,farA⟩:=spinCollar_angular_extension f ap (fun p h=>sf p (h.trans_le ae))
    (fun r hr x=>by rw [spinCollar_x_deriv _ _ ((sf _ (hr.trans_le ae)).differentiableAt (by simp))];exact good (x,r) hr)
    (fun r hr x=>by simpa only [spinCylinderTranslate,Int.cast_one] using fdeck 1 (x,r) (hr.trans_le ae))
  have back (p:R2):(A.symm p).2=p.2:=(ha (A.symm p)).symm.trans (congrArg Prod.snd (A.apply_symm_apply p))
  have backDeck (m:ℤ) (p:R2):A.symm (spinCylinderTranslate m p)=spinCylinderTranslate m (A.symm p):=spinCylinder_inverse_deck A.toHomeomorph da m p
  let G (p:R2):=g (A.symm p)
  have sG (p:R2) (hp:|p.2|<e):ContDiffAt ℝ ∞ G p:=(sg _ (by rw [back];exact hp)).comp p A.symm.contMDiff.contDiff.contDiffAt
  have dG (m:ℤ) (p:R2) (hp:|p.2|<e):G (spinCylinderTranslate m p)=G p:=by
    change g (A.symm (spinCylinderTranslate m p))=_
    rw [backDeck,gdeck m _ (by rw [back];exact hp)]
  have G0 (x:ℝ):G (x,0)=0:=by
    have idA:A.symm (x,0)=((A.symm (x,0)).1,0):=Prod.ext rfl (back (x,0))
    change g (A.symm (x,0))=0
    rw [idA];exact zero _
  have normalG (x:ℝ):0<deriv (fun r:ℝ=>G (x,r)) 0:=by
    have df:=spinCollar_normal_derivative (A.symm:R2→R2) g x back zero (A.symm.contMDiff.contDiff.differentiable (by simp) _) ((sg _ (by rw [back];exact s0)).differentiableAt (by simp))
    exact df ▸ normal _
  have Gpos (x:ℝ):0<fderiv ℝ G (x,0) (0,1):=by rw [←spinCollar_r_deriv _ _ ((sG _ s0).differentiableAt (by simp))];exact normalG x
  obtain ⟨b,bp,be,bgood⟩:=spinCollar_positive_derivative_strip G ep (0,1) (fun _=>0) sG (fun m p h=>by rw [add_zero];exact dG m p h) Gpos
  obtain ⟨t,tp,N,_,nd,nearN,farN⟩:=spinCollar_radial_extension G bp (fun p h=>sG p (h.trans_le be))
    (fun x r hr=>by rw [spinCollar_r_deriv _ _ ((sG _ (hr.trans_le be)).differentiableAt (by simp))];exact bgood (x,r) hr)
    G0 (fun m p h=>dG m p (h.trans_le be))
  let K:=A.trans N
  refine ⟨min (a/4) t,lt_min (by linarith) tp,K,fun m p=>(congrArg N (da m p)).trans (nd m (A p)),?_,?_⟩
  · intro p hp
    have ea:=nearA p (hp.trans (min_le_left _ _))
    have en:=nearN (A p) (by rw [ha];exact hp.trans (min_le_right _ _))
    change N (A p)=H p
    rw [en]
    have left:(A p).1=f p:=by rw [ea]
    have right:G (A p)=g p:=congrArg g (A.symm_apply_apply p)
    exact Prod.ext left right
  · intro p hp
    have ea:=farA p (by linarith)
    change N (A p)=p
    rw [ea,farN p (be.trans hp)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_extend_positive_germ
