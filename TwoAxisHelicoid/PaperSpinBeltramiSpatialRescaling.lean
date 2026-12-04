import TwoAxisHelicoid.PaperSpinFamilyAtSmallCoefficient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff ComplexConjugate

def spinScalePlane (r : ℝ) (hr : r ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := (r:ℂ)*z
  invFun z := (r:ℂ)⁻¹*z
  left_inv z := by simp [Complex.ofReal_ne_zero.mpr hr]
  right_inv z := by simp [Complex.ofReal_ne_zero.mpr hr]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem spinScalePlane_hasFDerivAt {r : ℝ} (hr : r≠0) (z : ℂ) :
    HasFDerivAt (spinScalePlane r hr) ((r:ℂ) • ContinuousLinearMap.id ℝ ℂ) z :=
  (hasFDerivAt_id z).const_mul (r:ℂ)

def SpinLocalBeltramiFamily.fromSpatialRescaling {μ : ℝ × ℂ → ℂ} {p r : ℝ} (hr : r ≠ 0)
    (C : SpinLocalBeltramiFamily (fun v => μ (v.1,(r : ℂ)*v.2)) p) : SpinLocalBeltramiFamily μ p := by
  let e := spinScalePlane r⁻¹ (inv_ne_zero hr)
  let E : C.time × ℂ → C.time × ℂ := fun x=> (x.1,e x.2)
  have hE : Continuous E := continuous_fst.prodMk (e.continuous.comp continuous_snd)
  refine {
    time := C.time
    time_open := C.time_open
    center := C.center
    disk := e ⁻¹' C.disk
    disk_open := C.disk_open.preimage e.continuous
    origin := ?_
    chart := fun t=>e.trans (C.chart t)
    dz := fun t z => (r⁻¹ : ℝ)*C.dz t (e z)
    dz_ne := fun t z=>mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr)) (C.dz_ne t (e z))
    chart_joint := C.chart_joint.comp (f:=E) hE
    inv_joint := e.symm.continuous.comp C.inv_joint
    dz_joint := continuous_const.mul (C.dz_joint.comp (f:=E) hE)
    beltrami := ?_ }
  · change (↑(r⁻¹):ℂ)*0∈C.disk
    rw [mul_zero]
    exact C.origin
  · intro t z hz
    have hd := (C.beltrami t (e z) hz).comp z (spinScalePlane_hasFDerivAt (inv_ne_zero hr) z)
    have he (z' : ℂ) : (r:ℂ)*e z' = z' := by
      change (r:ℂ)*((↑(r⁻¹):ℂ)*z')=z'
      simp [Complex.ofReal_ne_zero.mpr hr]
    rw [he] at hd
    let c := ((r⁻¹ : ℝ) : ℂ)
    let D := C.dz t (e z)
    let m := μ (t.1,z)
    have hmap : (spinWirtingerLinear D (m*D)).comp (c • ContinuousLinearMap.id ℝ ℂ) =
        spinWirtingerLinear (c*D) (m*(c*D)) := by
      ext y
      change D*(c*y)+(m*D)*conj (c*y) = c*D*y + m*(c*D)*conj y
      rw [map_mul,show conj c = c from Complex.conj_ofReal _]
      ring
    exact hmap ▸ hd

theorem spinLocalBeltramiFamily_of_center_zero {μ : ℝ × ℂ → ℂ} (hμ : ContDiff ℝ ∞ μ) {p : ℝ} (hz : μ (p,0)=0) :
    Nonempty (SpinLocalBeltramiFamily μ p) := by
  obtain ⟨r,hr,hsmall⟩ := spinSmoothFamily_exists_small_scale hμ hz
  let hF := spinPlaneFamilyAtScale_smooth hμ r
  obtain ⟨d,hd,hdopen,horigin⟩ := mem_nhds_iff.mp spinAngleProjection_plane
  have C : SpinLocalBeltramiFamily (fun v => μ (v.1,(r:ℂ)*v.2)) p := by
    refine spinFamilyAtSmallCoefficient _ p (spinSmoothFamilyCoefficients hF) (spinSmoothFamilyCoefficients_continuous hF) hsmall d hdopen horigin ?_
    intro t z h
    have he := congrArg (fun f : SpinWienerFunction => f (spinPlaneTorus z)) (spinSmoothFamilyCoefficients_synthesis hF t)
    change spinPlaneSynthesis (spinSmoothFamilyCoefficients hF t) z = μ (t,(r:ℂ)*spinAngleProjection (spinTorusAngles (spinPlaneTorus z))) at he
    exact he.trans (congrArg (fun y => μ (t,(r:ℂ)*y)) (hd h))
  exact ⟨C.fromSpatialRescaling hr.ne'⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinLocalBeltramiFamily_of_center_zero
