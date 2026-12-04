import TwoAxisHelicoid.PaperSpinCircleLiftDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped ContDiff
local notation "R2" => ℝ × ℝ

def spinCollarTangentCoefficient (H:R2→R2) (x:ℝ):ℝ:=(fderiv ℝ H (x,0) (1,0)).1
def spinCollarNormalCoefficient (H:R2→R2) (x:ℝ):ℝ:=(fderiv ℝ H (x,0) (0,1)).2

theorem spinCollarSliceDerivative (H:R2→R2) (x:ℝ) (diff:DifferentiableAt ℝ H (x,0)):
    HasDerivAt (fun y:ℝ=>H (y,0)) (fderiv ℝ H (x,0) (1,0)) x ∧
      HasDerivAt (fun r:ℝ=>H (x,r)) (fderiv ℝ H (x,0) (0,1)) 0:=by
  have ang:HasDerivAt (fun u:ℝ=>(u,(0:ℝ))) ((1:ℝ),(0:ℝ)) x:=(hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  have rad:HasDerivAt (fun u:ℝ=>(x,u)) ((0:ℝ),(1:ℝ)) 0:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ⟨diff.hasFDerivAt.comp_hasDerivAt (f:=fun u=>(u,0)) x ang,diff.hasFDerivAt.comp_hasDerivAt (f:=fun u=>(x,u)) 0 rad⟩

theorem spinCollarCoefficients_nonzero {H:R2→R2} (x:ℝ) (diff:DifferentiableAt ℝ H (x,0))
    (inj:Injective (fderiv ℝ H (x,0))) (zero:∀y,(H (y,0)).2=0):
    spinCollarTangentCoefficient H x≠0 ∧ spinCollarNormalCoefficient H x≠0:=by
  let D:=fderiv ℝ H (x,0)
  let a:=D (1,0)
  let b:=D (0,1)
  have slice:HasDerivAt (fun y:ℝ=>(H (y,0)).2) a.2 x:=(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (spinCollarSliceDerivative H x diff).1
  have az:a.2=0:=by
    have e: (fun y:ℝ=>(H (y,0)).2)=fun _=>0:=funext zero
    rw [e] at slice;exact slice.unique (hasDerivAt_const _ _)
  have an:a.1≠0:=by
    intro h
    have e:a=0:=Prod.ext h az
    have z:((1:ℝ),(0:ℝ))=0:=inj (e.trans D.map_zero.symm)
    exact one_ne_zero (congrArg Prod.fst z)
  refine ⟨an,?_⟩
  change b.2≠0
  intro bz
  have e:b=(b.1/a.1) • a:=by
    apply Prod.ext
    · change b.1=b.1/a.1*a.1;rw [div_mul_cancel₀ _ an]
    · change b.2=b.1/a.1*a.2;rw [az,bz,mul_zero]
  have inj':((0:ℝ),(1:ℝ))=(b.1/a.1) • ((1:ℝ),(0:ℝ)):=inj (e.trans (D.map_smul _ _).symm)
  have fin:=congrArg Prod.snd inj'
  change (1:ℝ)=b.1/a.1*0 at fin
  simp at fin

theorem spinCollarCoefficients_continuous {H:R2→R2} (sm:∀x:ℝ,ContDiffAt ℝ ∞ H (x,0)):
    Continuous (spinCollarTangentCoefficient H) ∧ Continuous (spinCollarNormalCoefficient H):=by
  have dC:Continuous (fun x:ℝ=>fderiv ℝ H (x,0)):=continuous_iff_continuousAt.mpr (fun x=>
    ((sm x).continuousAt_fderiv (by simp)).comp (f:=fun y:ℝ=>(y,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const))
  exact ⟨continuous_fst.comp (dC.clm_apply continuous_const),continuous_snd.comp (dC.clm_apply continuous_const)⟩

theorem spin_continuous_nonvanishing_sign (w:ℝ→ℝ) (cw:Continuous w) (nw:∀x,w x≠0):
    (∀x,0<w x) ∨ (∀x,w x<0):=by
  by_cases a:0<w 0
  · left;intro x
    by_contra! b
    obtain ⟨t,tz⟩:=mem_range_of_exists_le_of_exists_ge cw ⟨x,b⟩ ⟨0,a.le⟩
    exact nw t tz
  · right;intro x
    by_contra! b
    obtain ⟨t,tz⟩:=mem_range_of_exists_le_of_exists_ge cw ⟨0,le_of_not_gt a⟩ ⟨x,b⟩
    exact nw t tz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollarCoefficients_nonzero
#print axioms TwoAxisHelicoid.Paper.spinCollarCoefficients_continuous
