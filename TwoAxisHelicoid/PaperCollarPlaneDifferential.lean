import TwoAxisHelicoid.PaperSmoothCircleNormalThickening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A positive complex normal to a regular curve makes the full real
Jacobian of its two-dimensional thickening invertible. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

theorem spin_plane_normal_linear_equiv (L : ℂ→L[ℝ]ℂ) (a : ℝ) (v : ℂ) (pos : 0<a) (nz : v≠0)
    (one : L 1=v) (imag : L I=(a:ℂ)*I*v) : ∃ e : ℂ ≃L[ℝ] ℂ,(e:ℂ→L[ℝ]ℂ)=L := by
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have dec : z=z.re • (1:ℂ)+z.im • I := by simp [Complex.real_smul]
    have form : L z=((z.re:ℂ)+((z.im*a:ℝ):ℂ)*I)*v := by
      calc
        L z = L (z.re • (1:ℂ)+z.im • I) := congrArg L dec
        _ = _ := by rw [map_add,map_smul,map_smul,one,imag];push_cast;simp only [Complex.real_smul];ring
    have c := (mul_eq_zero.mp (form.symm.trans hz)).resolve_right nz
    apply Complex.ext
    · simpa using congrArg Complex.re c
    · have e : z.im*a=0 := by simpa using congrArg Complex.im c
      exact (mul_eq_zero.mp e).resolve_right pos.ne'
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_normal_thickening_has_inv_derivative (u : RegularSpinCurve Y) {F : SpinThickMap Y} {a : OrientationCircle→ℝ}
    (old : SpinNormalThickening u F a) (t : ℝ) (pos : 0<a (t:OrientationCircle)) :
    let c := chartAt ℂ (u.map (t:OrientationCircle))
    ∃ h : ℂ ≃L[ℝ] ℂ,HasStrictFDerivAt (c ∘ spinThickParameter F) (h:ℂ→L[ℝ]ℂ) (t:ℂ) := by
  intro c
  let g := c ∘ spinThickParameter F
  let p := u.map (t:OrientationCircle)
  let f := circleRealParameter u.map
  let L := fderiv ℝ g (t:ℂ)
  let v := deriv (c ∘ f) t
  have center (x : ℝ) : spinThickParameter F (x:ℂ)=u.map (x:OrientationCircle) := by
    simpa [spinThickParameter] using old.center (x:OrientationCircle)
  have src : spinThickParameter F (t:ℂ)∈c.source := by rw [center];exact mem_chart_source ℂ _
  have smooth : ContDiffAt ℝ ∞ g (t:ℂ) := ((smoothSurfaceChart_at p src).comp (t:ℂ) (old.smooth t)).contDiffAt
  have d : HasFDerivAt g L (t:ℂ) := (smooth.differentiableAt (by simp)).hasFDerivAt
  have reC : g ∘ Complex.ofReal = c ∘ f := funext (fun x=>congrArg c (center x))
  have one : L 1=v := by
    have eq := (d.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt).deriv
    change deriv (g ∘ Complex.ofReal) t=L 1 at eq
    rw [reC] at eq
    exact eq.symm
  let R := fun s : ℝ=>(t:ℂ)+(s:ℂ)*I
  have Rz : R 0=(t:ℂ) := by simp [R]
  have dR : HasDerivAt R I 0 := by
    simpa [R] using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (t:ℂ)
  have dr : HasDerivAt (g ∘ R) (L I) 0 := ((Rz ▸ d) : HasFDerivAt g L (R 0)).comp_hasDerivAt 0 dR
  have rc : g ∘ R = fun s : ℝ=>c (F ((t:OrientationCircle),s)) := by
    funext s
    simp [g,R,spinThickParameter]
  have imag : L I=(a (t:OrientationCircle):ℂ)*I*v := by
    rw [rc] at dr
    exact dr.unique (old.radial t p (mem_chart_source ℂ _))
  obtain ⟨h,eq⟩ := spin_plane_normal_linear_equiv L _ v pos (u.regular t) one imag
  exact ⟨h,eq ▸ smooth.hasStrictFDerivAt (by simp)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_normal_thickening_has_inv_derivative
