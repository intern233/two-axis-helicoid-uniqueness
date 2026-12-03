import TwoAxisHelicoid.PaperIntrinsicAffineCurveVelocity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Smooth compactly supported complex charges on the parameter circle. Their values
distinguish every distinct pair for which at least one point is in the positive locus;
at the zeros the charge and its derivative both vanish. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1100000

def orientationCirclePhase : C(OrientationCircle,ℂ) :=
  ⟨fun t=>(AddCircle.toCircle t : ℂ),continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

theorem orientationCirclePhase_embedding : Topology.IsEmbedding orientationCirclePhase := by
  let e := AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero
  have eq : (orientationCirclePhase : OrientationCircle→ℂ)=(fun t=>(e t:ℂ)) := by
    funext t
    change (AddCircle.toCircle t:ℂ)=(AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero t:ℂ)
    rw [AddCircle.homeomorphCircle_apply]
  rw [eq]
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

theorem orientationCirclePhase_norm (t : OrientationCircle) : ‖orientationCirclePhase t‖=1 :=
  (AddCircle.toCircle t).norm_coe

theorem orientationCirclePhase_smooth : ContDiff ℝ ∞ (circleRealParameter orientationCirclePhase) := by
  have eq : (circleRealParameter orientationCirclePhase : ℝ→ℂ)=fun t : ℝ=>
      Complex.exp (((2*Real.pi/(1:ℝ)*t:ℝ):ℂ)*I) := by
    funext t
    change (AddCircle.toCircle (t:OrientationCircle):ℂ)=_
    rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
  rw [eq]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

structure SurfaceCircleBump where
  value : C(OrientationCircle,ℝ)
  nonneg : ∀ t,0≤value t
  smooth : ContDiff ℝ ∞ (circleRealParameter value)

def SurfaceCircleBump.charge (β : SurfaceCircleBump) : C(OrientationCircle,ℂ) :=
  ⟨fun t=>(β.value t:ℂ)*orientationCirclePhase t,(Complex.continuous_ofReal.comp β.value.continuous).mul orientationCirclePhase.continuous⟩

theorem SurfaceCircleBump.charge_smooth (β : SurfaceCircleBump) : ContDiff ℝ ∞ (circleRealParameter β.charge) :=
  (Complex.ofRealCLM.contDiff.comp β.smooth).mul orientationCirclePhase_smooth

theorem SurfaceCircleBump.charge_norm (β : SurfaceCircleBump) (t : OrientationCircle) : ‖β.charge t‖=β.value t := by
  change ‖(β.value t:ℂ)*orientationCirclePhase t‖=_
  rw [norm_mul,orientationCirclePhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (β.nonneg t)]

theorem SurfaceCircleBump.charge_tsupport (β : SurfaceCircleBump) : tsupport β.charge=tsupport β.value := by
  apply congrArg closure
  ext t
  change β.charge t≠0 ↔ β.value t≠0
  rw [←β.charge_norm,norm_ne_zero_iff]

theorem SurfaceCircleBump.charge_distinguishes (β : SurfaceCircleBump) {s t : OrientationCircle}
    (st : s≠t) (nz : β.value s≠0 ∨ β.value t≠0) : β.charge s≠β.charge t := by
  intro h
  have v : β.value s=β.value t := by rw [←β.charge_norm s,←β.charge_norm t,h]
  have nn : β.value t≠0 := nz.elim (fun n=>v ▸ n) id
  change (β.value s:ℂ)*orientationCirclePhase s=(β.value t:ℂ)*orientationCirclePhase t at h
  rw [v] at h
  exact st (orientationCirclePhase_embedding.injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr nn) h))

theorem SurfaceCircleBump.charge_value_and_derivative_zero (β : SurfaceCircleBump) (t : ℝ)
    (h : β.value (t:OrientationCircle)=0) : β.charge (t:OrientationCircle)=0 ∧ deriv (circleRealParameter β.charge) t=0 := by
  have v : circleRealParameter β.value t=0 := h
  have lo : IsLocalMin (circleRealParameter β.value) t :=
    Eventually.of_forall (fun s=>v.symm ▸ β.nonneg (s:OrientationCircle))
  have dz := lo.deriv_eq_zero
  have dR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((β.smooth.differentiable (by simp) t).hasDerivAt)
  have dP := (orientationCirclePhase_smooth.differentiable (by simp) t).hasDerivAt
  have d := (dR.mul dP).deriv
  change deriv (circleRealParameter β.charge) t=_ at d
  refine ⟨?_,?_⟩
  · change (β.value (t:OrientationCircle):ℂ)*_=0
    rw [h,Complex.ofReal_zero,zero_mul]
  · rw [d]
    simp [v,dz]

theorem surfaceCircleBump_within_open {U : Set OrientationCircle} (op : IsOpen U) (p : OrientationCircle) (hp : p∈U) :
    ∃ β : SurfaceCircleBump,β.value p=1 ∧ tsupport β.value⊆U := by
  let d := orientationCirclePhase
  obtain ⟨V,ov,hV⟩ := orientationCirclePhase_embedding.isInducing.isOpen_iff.mp op
  have vp : d p∈V := by change p∈d ⁻¹' V; rwa [hV]
  obtain ⟨ε,ep,inc⟩ := Metric.isOpen_iff.mp ov _ vp
  let β : ContDiffBump (d p) := ⟨ε/4,ε/2,by linarith,by linarith⟩
  let ρ : C(OrientationCircle,ℝ) := ⟨β ∘ d,β.continuous.comp d.continuous⟩
  refine ⟨⟨ρ,fun t=>β.nonneg,β.contDiff.comp orientationCirclePhase_smooth⟩,β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le),?_⟩
  intro t ht
  have z := tsupport_comp_subset_preimage (g:=β) (f:=d) d.continuous ht
  change d t∈tsupport β at z
  rw [β.tsupport_eq] at z
  have m : d t∈ball (d p) ε := lt_of_le_of_lt z (by change ε/2<ε;linarith)
  rw [←hV]
  exact inc m

end TwoAxisHelicoid.Paper
