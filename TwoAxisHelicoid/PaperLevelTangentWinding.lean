import TwoAxisHelicoid.PaperContinuousHeightSecants
import TwoAxisHelicoid.PlaneCircleWinding

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff

private theorem direction_smul_positive {t : ℝ} (ht : 0<t) {v : ℂ} (h : v≠0) :
    planeOrientationDirection (t • v)=planeOrientationDirection v := by
  conv_lhs => rw [←planeOrientationDirection_reconstruct h,smul_smul]
  exact planeOrientationDirection_scaled_ray (mul_pos ht (norm_pos_iff.mpr h)) _

/-- The horizontal tangent to the oriented lines of constant physical
height has zero winding on every sufficiently large parameter circle.
Interior osculations and changes in the direction of a plane tangent
are allowed. -/
theorem height_level_tangent_winding_zero {P : ℂ → ℂ} {R : ℝ} (rp : 0≤R)
    (smooth : ∀ z : ℂ,R≤‖z‖ → ContDiffAt ℝ 1 P z)
    (regular : ∀ z : ℂ,R≤‖z‖ → fderiv ℝ P z I≠0)
    (apart : ∀ z w : ℂ,R≤‖z‖ → R≤‖w‖ → z.re=w.re → z≠w → P z≠P w)
    (escape : ∀ A B : ℝ,∃ L : ℝ,∀ w : ℂ,L<‖w‖ → |w.re|≤A → B<‖P w‖) :
    ∃ B : ℝ,0<B ∧ ∀ r : ℝ,B≤r →
      HasOrientationCircleDegree (fun a =>
        planeOrientationDirection (fderiv ℝ P (r • orientationRay a) I)) 0 := by
  have cp : ContinuousOn P {z | R≤‖z‖} := fun z h => (smooth _ h).continuousAt.continuousWithinAt
  obtain ⟨Q,qc,qe,T,tp,far⟩ := far_height_secant_ne_zero_after_filling rp cp apart escape
  obtain ⟨A,ac,a0,sec⟩ := continuous_height_secant_mean smooth
  refine ⟨R+T,add_pos_of_nonneg_of_pos rp tp,?_⟩
  intro r rg
  have rpos : 0<r := (add_pos_of_nonneg_of_pos rp tp).trans_le rg
  let z := fun a => r • orientationRay a
  have zn (a : OrientationCircle) : ‖z a‖=r := by simp [z,Real.norm_of_nonneg rpos.le]
  let h := fun s => (1-orientationBlend s)*T
  have hc : Continuous h := (continuous_const.sub orientationBlend_continuous).mul continuous_const
  have bounds (s : ℝ) : h s∈Icc 0 T := by
    have b := orientationBlend_mem s
    exact ⟨mul_nonneg (sub_nonneg.mpr b.2) tp.le,mul_le_of_le_one_left tp.le (by linarith [b.1])⟩
  have aNe (s : ℝ) (a : OrientationCircle) : A (h s,z a)≠0 := by
    have b := bounds s
    have zr : R≤‖z a‖ := by rw [zn]; linarith
    by_cases n : h s=0
    · rw [n,a0 _ zr]
      exact regular _ zr
    have nz : 0<h s := lt_of_le_of_ne b.1 (Ne.symm n)
    have sh : R+h s≤‖z a‖ := by rw [zn]; linarith [b.2]
    have zz : ‖(h s:ℂ)*I‖=h s := by simp [Real.norm_of_nonneg b.1]
    have z2 : R≤‖z a+(h s:ℂ)*I‖ := by
      have v := norm_sub_le (z a+(h s:ℂ)*I) ((h s:ℂ)*I)
      rw [add_sub_cancel_right,zz] at v
      linarith
    have diff : z a+(h s:ℂ)*I≠z a := by
      intro e
      have zero : (h s:ℂ)*I=0 := by simpa using e
      exact (mul_ne_zero (ofReal_ne_zero.mpr nz.ne') I_ne_zero) zero
    have nd := apart _ _ z2 zr (by simp) diff
    intro zero
    have q := sec _ _ b.1 sh
    rw [zero,smul_zero] at q
    exact nd (sub_eq_zero.mp q.symm)
  let L := fun x : ℝ×OrientationCircle => planeOrientationDirection (A (h x.1,z x.2))
  have cz : Continuous z := orientationRay_continuous.const_smul r
  have lc : Continuous L := continuous_iff_continuousAt.mpr fun p =>
    (planeOrientationDirection_continuousAt (aNe p.1 p.2)).comp
      (f:=fun x : ℝ×OrientationCircle => A (h x.1,z x.2))
      (ac.comp ((hc.comp continuous_fst).prodMk (cz.comp continuous_snd))).continuousAt
  let H := fun w : ℂ => Q (w+(T:ℂ)*I)-Q w
  have hNe (w : ℂ) : H w≠0 := sub_ne_zero.mpr (far T le_rfl w)
  have cH : Continuous H := (qc.comp (continuous_id.add continuous_const)).sub qc
  have cdir : Continuous (planeOrientationDirection ∘ H) := continuous_iff_continuousAt.mpr fun w =>
    (planeOrientationDirection_continuousAt (hNe w)).comp cH.continuousAt
  have D := disk_boundary_winding_zero (p:=(0:ℂ)) rpos.le cdir.continuousOn
  have start : HasOrientationCircleDegree (fun a => L (0,a)) 0 := by
    convert D using 1
    funext a
    have h0 : h 0=T := by simp [h]
    have zr : R≤‖z a‖ := by rw [zn]; linarith
    have zt : R≤‖z a+(T:ℂ)*I‖ := by
      have v := norm_sub_le (z a+(T:ℂ)*I) ((T:ℂ)*I)
      simp only [add_sub_cancel_right,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg tp.le,zn] at v
      linarith
    have sh := sec T (z a) tp.le (by rwa [zn])
    have p := direction_smul_positive tp (v:=A (T,z a)) (h0 ▸ aNe 0 a)
    change planeOrientationDirection (A (h 0,z a))=planeOrientationDirection (H (0+z a))
    rw [h0,zero_add,←p,sh]
    simp only [H,qe _ zr,qe _ zt]
  have fin := start.family (t:=1) lc
  have h1 : h 1=0 := by simp [h]
  convert fin using 1
  funext a
  change _=planeOrientationDirection (A (h 1,z a))
  rw [h1,a0 _ (by rw [zn]; linarith)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.height_level_tangent_winding_zero
