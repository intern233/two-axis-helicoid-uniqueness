import TwoAxisHelicoid.PaperSpinCircleAnnulusIsotopy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "R2" => ℝ × ℝ
local notation "I2" => 𝓘(ℝ,R2)

def spinTriangularMap (f:R2→ℝ) (p:R2):R2:=(p.1,f p)

theorem spinTriangularMap_bijective {f:R2→ℝ} (bij:∀x:ℝ,Bijective (fun r:ℝ=>f (x,r))):Bijective (spinTriangularMap f):=by
  constructor
  · rintro ⟨x,r⟩ ⟨y,s⟩ eq
    have xy:x=y:=congrArg Prod.fst eq
    subst y;exact Prod.ext rfl ((bij x).1 (congrArg Prod.snd eq))
  · rintro ⟨y,s⟩
    obtain ⟨r,rr⟩:=(bij y).2 s
    exact ⟨(y,r),Prod.ext rfl rr⟩

theorem spinTriangularMap_derivative_injective {f:R2→ℝ} (sf:ContDiff ℝ ∞ f)
    (nz:∀x r:ℝ,deriv (fun v:ℝ=>f (x,v)) r≠0) (p:R2):
    Injective (fderiv ℝ (spinTriangularMap f) p):=by
  let L:=fderiv ℝ (spinTriangularMap f) p
  have sm:ContDiff ℝ ∞ (spinTriangularMap f):=contDiff_fst.prodMk sf
  have df:HasFDerivAt (spinTriangularMap f) L p:=(sm.differentiable (by simp) p).hasFDerivAt
  have hfst (w:R2):(L w).1=w.1:=by
    have eq:=((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p df).unique (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    exact congrArg (fun A:R2→L[ℝ]ℝ=>A w) eq
  have slice:HasDerivAt (fun r:ℝ=>(p.1,r)) ((0:ℝ),1) p.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df':HasFDerivAt (spinTriangularMap f) L (p.1,p.2):=df
  have hcoord:HasDerivAt (fun r:ℝ=>spinTriangularMap f (p.1,r)) (L (0,1)) p.2:=df'.comp_hasDerivAt (f:=fun r:ℝ=>(p.1,r)) p.2 slice
  have hsnd:(L (0,1)).2=deriv (fun r:ℝ=>f (p.1,r)) p.2:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 hcoord).deriv.symm
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,w⟩ eq
  have vz:v=0:=(hfst (v,w)).symm.trans (congrArg Prod.fst eq)
  subst v
  have dec:((0:ℝ),w)=w • ((0:ℝ),(1:ℝ)):=by simp
  change L (0,w)=0 at eq
  rw [dec,map_smul] at eq
  have e:=congrArg Prod.snd eq
  change w*(L (0,1)).2=0 at e
  rw [hsnd] at e
  exact Prod.ext rfl ((mul_eq_zero.mp e).resolve_right (nz _ _))

def spinTriangularDiffeomorphism {f:R2→ℝ} (sf:ContDiff ℝ ∞ f)
    (nz:∀x r:ℝ,deriv (fun v:ℝ=>f (x,v)) r≠0) (bij:∀x:ℝ,Bijective (fun r:ℝ=>f (x,r))):R2 ≃ₘ^∞⟮I2,I2⟯ R2 where
  toEquiv:=Equiv.ofBijective _ (spinTriangularMap_bijective bij)
  contMDiff_toFun:=(contDiff_fst.prodMk sf).contMDiff
  contMDiff_invFun:=(spin_plane_smooth_inverse _ (contDiff_fst.prodMk sf) (spinTriangularMap_bijective bij) (spinTriangularMap_derivative_injective sf nz)).contMDiff

def spinSwapDiffeo:R2 ≃ₘ^∞⟮I2,I2⟯ R2:=(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph

def spinAngularDiffeomorphism {f:R2→ℝ} (sf:ContDiff ℝ ∞ f)
    (nz:∀r x:ℝ,deriv (fun v:ℝ=>f (v,r)) x≠0) (bij:∀r:ℝ,Bijective (fun x:ℝ=>f (x,r))):R2 ≃ₘ^∞⟮I2,I2⟯ R2:=
  (spinSwapDiffeo.trans (spinTriangularDiffeomorphism (f:=fun p=>f (p.2,p.1)) (sf.comp (contDiff_snd.prodMk contDiff_fst)) nz bij)).trans spinSwapDiffeo

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTriangularDiffeomorphism
#print axioms TwoAxisHelicoid.Paper.spinAngularDiffeomorphism
