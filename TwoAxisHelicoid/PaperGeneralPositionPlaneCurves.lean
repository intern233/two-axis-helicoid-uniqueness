import TwoAxisHelicoid.PaperTripleCollisionParameterSets

/-! Simultaneous transversality and triple-point avoidance for two-complex-parameter
perturbations of a planar curve, including any prescribed countable set of targets. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1800000

theorem planeTriangularCriticalImage_null (A : ℂ × ℂ→ℂ) (S : Set (ℂ × ℂ))
    (diff : ∀ x∈S,DifferentiableAt ℝ A x)
    (critical : ∀ x∈S,(fderiv ℝ (fun z=>A (z,x.2)) x.1).det=0) :
    volume ((fun x=>(A x,x.2)) '' S)=0 := by
  let F := fun x=>(A x,x.2)
  have dF (x : ℂ × ℂ) (hx : x∈S) : DifferentiableAt ℝ F x := (diff x hx).prodMk differentiableAt_snd
  have _ : (volume : Measure (ℂ × ℂ)).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
  have _ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := ⟨⟩
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f':=fun x=>fderiv ℝ F x)
    (fun x hx=>(dF x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  let B := fun z : ℂ=>A (z,x.2)
  obtain ⟨v,kv,nv⟩ := (LinearMap.ker ((fderiv ℝ B x.1):ℂ →ₗ[ℝ] ℂ)).ne_bot_iff.mp
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp (critical x hx))
  let j := fun t : ℝ=>x.1+t • v
  let J := fun t : ℝ=>(j t,x.2)
  have j0 : j 0=x.1 := by simp [j]
  have J0 : J 0=x := by simp [J,j]
  have dj : HasDerivAt j v 0 := by
    have h0 : HasDerivAt (fun t : ℝ => t • v) ((1:ℝ) • v) 0 := (hasDerivAt_id (0:ℝ)).smul_const v
    simpa only [one_smul] using h0.const_add x.1
  have dJ : HasDerivAt J (v,0) 0 := dj.prodMk (hasDerivAt_const _ _)
  have BB : DifferentiableAt ℝ B x.1 := (diff x hx).comp x.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have dB0 : HasFDerivAt B (fderiv ℝ B x.1) (j 0) := by simpa only [j0] using BB.hasFDerivAt
  have dF0 : HasFDerivAt F (fderiv ℝ F x) (J 0) := by simpa only [J0] using (dF x hx).hasFDerivAt
  have same := (dF0.comp_hasDerivAt 0 dJ).unique ((dB0.comp_hasDerivAt 0 dj).prodMk (hasDerivAt_const _ x.2))
  have nz : (v,(0:ℂ))≠0 := fun h=>nv (congrArg Prod.fst h)
  change fderiv ℝ B x.1 v=0 at kv
  have ker : fderiv ℝ F x (v,0)=0 := by rw [same,kv];rfl
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun eq=>nz (show (v,(0:ℂ))∈(⊥:Submodule ℝ (ℂ × ℂ)) from eq ▸ (show (v,(0:ℂ))∈LinearMap.ker ((fderiv ℝ F x): (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) from ker)))

def firstParameterOfDoubleCharge (f ψ : ℝ→ℂ) (p : ℂ × ℂ) : ℂ :=
  let v := fun t : ℝ=>f t+ψ t^2*p.2
  crossingParameterMap v v ψ ψ p.1

theorem doubleChargeCriticalParameters_null (f ψ : ℝ→ℂ) (U : Set ℝ)
    (df : ∀ t∈U,DifferentiableAt ℝ f t) (dψ : ∀ t∈U,DifferentiableAt ℝ ψ t) :
    let A := firstParameterOfDoubleCharge f ψ
    let S : Set (ℂ × ℂ) := {x | x.1.re∈U ∧ x.1.im∈U ∧ ψ x.1.re≠ψ x.1.im ∧
      (fderiv ℝ (fun z=>A (z,x.2)) x.1).det=0}
    volume ((fun x=>(A x,x.2)) '' S)=0 := by
  intro A S
  apply planeTriangularCriticalImage_null A S _ (fun x hx=>hx.2.2.2)
  intro x hx
  have l : DifferentiableAt ℝ (fun y : ℂ × ℂ=>y.1.re) x := Complex.reCLM.differentiableAt.comp x differentiableAt_fst
  have r : DifferentiableAt ℝ (fun y : ℂ × ℂ=>y.1.im) x := Complex.imCLM.differentiableAt.comp x differentiableAt_fst
  have a := (dψ _ hx.1).comp x l
  have b := (dψ _ hx.2.1).comp x r
  exact realDifferentiableAt_complex_quotient ((((df _ hx.2.1).comp x r).add ((b.pow 2).mul differentiableAt_snd)).sub
    (((df _ hx.1).comp x l).add ((a.pow 2).mul differentiableAt_snd))) (a.sub b) (sub_ne_zero.mpr hx.2.2.1)

theorem small_double_charge_in_general_position (f ψ : ℝ→ℂ) (U : Set ℝ)
    (df : ∀ t∈U,DifferentiableAt ℝ f t) (dψ : ∀ t∈U,DifferentiableAt ℝ ψ t)
    (Q : Set ℂ) (count : Q.Countable) (ε : ℝ) (ep : 0<ε) :
    ∃ p : ℂ × ℂ,‖p‖<ε ∧
      (∀ t∈U,ψ t≠0 → doubleChargedPlaneCurve f ψ p t∉Q) ∧
      (∀ a∈U,∀ b∈U,∀ c∈U,ψ a≠ψ b → ψ a≠ψ c → ψ b≠ψ c →
        doubleChargedPlaneCurve f ψ p a=doubleChargedPlaneCurve f ψ p b →
        doubleChargedPlaneCurve f ψ p a≠doubleChargedPlaneCurve f ψ p c) ∧
      (∀ a∈U,∀ b∈U,ψ a≠ψ b → doubleChargedPlaneCurve f ψ p a=doubleChargedPlaneCurve f ψ p b →
        crossingDeterminant (deriv (doubleChargedPlaneCurve f ψ p) a) (deriv (doubleChargedPlaneCurve f ψ p) b)≠0) := by
  classical
  let A := firstParameterOfDoubleCharge f ψ
  let S : Set (ℂ × ℂ) := {x | x.1.re∈U ∧ x.1.im∈U ∧ ψ x.1.re≠ψ x.1.im ∧ (fderiv ℝ (fun z=>A (z,x.2)) x.1).det=0}
  let C := (fun x : ℂ × ℂ=>(A x,x.2)) '' S
  let T : Set (ℂ × ℂ) := {x | x.1.re∈U ∧ x.1.im∈U ∧ x.2.re∈U ∧ ψ x.1.re≠ψ x.1.im ∧ ψ x.1.re≠ψ x.2.re ∧ ψ x.1.im≠ψ x.2.re}
  let D := tripleCollisionParameter f ψ '' T
  let L : Set (ℂ × ℂ) := {x | x.1.re∈U ∧ ψ x.1.re≠0}
  let M := fun q=>chargedPointCollisionParameter f ψ q '' L
  let V := C∪D∪⋃ q∈Q,M q
  have nc : volume C=0 := doubleChargeCriticalParameters_null f ψ U df dψ
  have nd : volume D=0 := tripleCollisionParameter_null f ψ U df dψ
  have nm : ∀ q,volume (M q)=0 := chargedPointCollisionParameter_null f ψ U df dψ
  have zero : volume V=0 := (measure_union_null (measure_union_null nc nd) ((measure_biUnion_null_iff count).mpr (fun q _ => nm q)))
  obtain ⟨p,hp,out⟩ : ∃ p∈ball (0:ℂ × ℂ) ε,p∉V := by
    by_contra! h
    have le : volume (ball (0:ℂ × ℂ) ε) ≤ volume V := measure_mono h
    have pos := isOpen_ball.measure_pos volume (⟨0,mem_ball_self ep⟩ : (ball (0:ℂ × ℂ) ε).Nonempty)
    rw [zero] at le
    exact (not_lt_of_ge le) pos
  refine ⟨p,by simpa only [mem_ball,dist_zero_right] using hp,?_,?_,?_⟩
  · intro t ht n mem
    apply out
    right
    apply mem_iUnion₂.mpr
    refine ⟨_,mem,?_⟩
    exact ⟨((t:ℂ),p.2),⟨ht,n⟩,chargedPointCollisionParameter_unique f ψ _ p n rfl⟩
  · intro a ha b hb c hc ab ac bc va vb
    apply out
    left;right
    exact ⟨(⟨a,b⟩,(c:ℂ)),⟨ha,hb,hc,ab,ac,bc⟩,tripleCollisionParameter_unique f ψ p ab ac bc va vb⟩
  · intro a ha b hb ab vals flat
    apply out
    left;left
    let w := fun t : ℝ=>f t+ψ t^2*p.2
    let y : ℂ:=⟨a,b⟩
    have curves : (fun t=>w t+ψ t*p.1)=doubleChargedPlaneCurve f ψ p := by funext t;unfold w doubleChargedPlaneCurve;ring
    have eq : A (y,p.2)=p.1 := by
      change (w b-w a)/(ψ a-ψ b)=p.1
      apply (div_eq_iff (sub_ne_zero.mpr ab)).mpr
      change f a+ψ a*p.1+ψ a^2*p.2=f b+ψ b*p.1+ψ b^2*p.2 at vals
      dsimp [w]
      linear_combination -vals
    have dw (t : ℝ) (ht : t∈U) : DifferentiableAt ℝ w t := (df t ht).add (((dψ t ht).pow 2).mul_const _)
    have aa := ((dw a ha).hasDerivAt.add ((dψ a ha).hasDerivAt.mul_const p.1)).deriv
    have bb := ((dw b hb).hasDerivAt.add ((dψ b hb).hasDerivAt.mul_const p.1)).deriv
    change deriv (fun t=>w t+ψ t*p.1) a=_ at aa
    change deriv (fun t=>w t+ψ t*p.1) b=_ at bb
    rw [←curves,aa,bb] at flat
    have crit := crossingParameterMap_critical w w ψ ψ y (dw a ha) (dw b hb) (dψ a ha) (dψ b hb) ab (by
      change crossingDeterminant (deriv w a+deriv ψ a*A (y,p.2)) (deriv w b+deriv ψ b*A (y,p.2))=0
      rwa [eq])
    exact ⟨(y,p.2),⟨ha,hb,ab,crit⟩,Prod.ext eq rfl⟩

end TwoAxisHelicoid.Paper
