import TwoAxisHelicoid.PaperSpinBranchDiskCharacter
import TwoAxisHelicoid.PaperSpinPlanarCurveHomotopy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Bundle SpinClosedScalarLoops
open scoped Topology ContDiff Manifold BigOperators

def spinStarCurve (p : ℂ) (R : C(OrientationCircle,ℝ)) : C(OrientationCircle,ℂ) :=
  ⟨fun a=>p+R a • orientationRay a,continuous_const.add (R.continuous.smul orientationRay_continuous)⟩

theorem spinStar_curve_injective (p : ℂ) (R : C(OrientationCircle,ℝ)) (pos : ∀ a,0<R a) :
    Injective (spinStarCurve p R) := by
  intro a b eq
  have h : R a • orientationRay a=R b • orientationRay b := add_left_cancel eq
  simpa only [planeOrientationDirection_scaled_ray (pos _)] using congrArg planeOrientationDirection h

theorem spinStar_curve_avoids_point (p e : ℂ) (R : C(OrientationCircle,ℝ)) (pos : ∀ a,0<R a)
    (sep : R (planeOrientationDirection (e-p)) ≠ ‖e-p‖) (a : OrientationCircle) :
    spinStarCurve p R a ≠ e := by
  intro eq
  have z : R a • orientationRay a=e-p := by
    change p+R a • orientationRay a=e at eq
    rw [←eq]; abel
  have dir : planeOrientationDirection (e-p)=a := by rw [←z,planeOrientationDirection_scaled_ray (pos a)]
  have length := congrArg norm z
  rw [norm_smul,Real.norm_of_nonneg (pos a).le,orientationRay_norm,mul_one] at length
  exact sep (dir ▸ length)

theorem spinStar_curve_factor_index (p : ℂ) (R : C(OrientationCircle,ℝ)) (pos : ∀ a,0<R a)
    {S : Finset ℂ} (sep : ∀ e∈S,R (planeOrientationDirection (e-p))≠‖e-p‖) (e : S) :
    let away := fun a hz => spinStar_curve_avoids_point p _ R pos (sep _ hz) a rfl
    wind (spinPlaneFactor (spinStarCurve p R) away e) =
      if ‖(e:ℂ)-p‖<R (planeOrientationDirection ((e:ℂ)-p)) then 1 else 0 := by
  intro away
  let θ := planeOrientationDirection ((e:ℂ)-p)
  let r := R θ
  let radius (t : unitInterval) : C(OrientationCircle,ℝ) :=
    ⟨fun a=>(1-t.1)*R a+t.1*r,(continuous_const.mul R.continuous).add continuous_const⟩
  have radpos (t : unitInterval) (a : OrientationCircle) : 0<radius t a := by
    change 0<(1-t.1)*R a+t.1*r
    by_cases z : t.1=0
    · simpa [z] using pos a
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (pos a).le)
        (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm z)) (pos θ))
  have fixed (t : unitInterval) : radius t θ=r := by change (1-t.1)*r+t.1*r=r; ring
  have ne (t : unitInterval) (a : OrientationCircle) : spinStarCurve p (radius t) a≠e :=
    spinStar_curve_avoids_point p e (radius t) (radpos t) (by rw [show planeOrientationDirection ((e:ℂ)-p)=θ from rfl,fixed]; exact sep e e.property) a
  let F (t : unitInterval) : W :=
    ⟨surfaceSpinCircleInterval (spinStarCurve p (radius t))-ContinuousMap.const _ (e:ℂ),
      fun u=>sub_ne_zero.mpr (ne t (u.1:OrientationCircle)),congrArg (·-(e:ℂ)) (spinCircle_interval_closed _)⟩
  have ca : Continuous (fun v:unitInterval=> (v.1:OrientationCircle)) :=
    (AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val
  have ct : Continuous (fun v : unitInterval × unitInterval => v.1.1) := continuous_subtype_val.comp continuous_fst
  have cb : Continuous (fun v : unitInterval × unitInterval => (v.2.1:OrientationCircle)) := ca.comp continuous_snd
  have cv : Continuous (fun v : unitInterval × unitInterval => (F v.1).val v.2) := by
    change Continuous (fun v : unitInterval × unitInterval => p+((1-v.1.1)*R (v.2.1:OrientationCircle)+v.1.1*r) • orientationRay (v.2.1:OrientationCircle)-(e:ℂ))
    exact (continuous_const.add ((((continuous_const.sub ct).mul (R.continuous.comp cb)).add
      (ct.mul continuous_const)).smul (orientationRay_continuous.comp cb))).sub continuous_const
  have start : F 0=spinPlaneFactor (spinStarCurve p R) away e := by
    apply Subtype.ext; apply ContinuousMap.ext; intro u
    change p+((1-(0:unitInterval).1)*_+(0:unitInterval).1*r) • _-(e:ℂ)=p+_ • _-(e:ℂ)
    simp
  have avoidOne : ∀ z∈({(e:ℂ)}:Finset ℂ),‖p-z‖≠r := by
    intro z hz
    have idz : z=(e:ℂ) := Finset.mem_singleton.mp hz
    rw [idz,norm_sub_rev]
    exact (sep _ e.property).symm
  let e1 : ↥({(e:ℂ)}:Finset ℂ) := ⟨e,Finset.mem_singleton_self _⟩
  have finish : F 1=spinPlaneFactor (spinRoundCircle p r) (spinRoundCircle_avoids p (pos θ) avoidOne) e1 := by
    apply Subtype.ext; apply ContinuousMap.ext; intro u
    change p+((1-(1:unitInterval).1)*_+(1:unitInterval).1*r) • _-(e:ℂ)=p+(r:ℂ)*_-(e:ℂ)
    simp [Complex.real_smul]
  have h := spin_family_winding_constant F cv 0 1
  rw [start,finish,spinRoundCircle_factor_index p (pos θ) avoidOne e1] at h
  simpa only [e1,norm_sub_rev p (e:ℂ)] using h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinStar_curve_factor_index
