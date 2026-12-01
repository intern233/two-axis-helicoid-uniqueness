import TwoAxisHelicoid.PlaneCircleWinding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.MorreyDisk

/-!
Linking by winding: a disk whose boundary winds around a fibre meets it.

A continuous map of the closed unit disk to the plane whose boundary loop has
nonzero circle degree around a point covers that point: otherwise the radial
contraction of the boundary inside the disk is a homotopy of direction maps
from a constant (degree zero) to the boundary (`HasOrientationCircleDegree.family`).
Composing with a real linear projection `π : 𝔼 → ℂ`, a disk in space whose
projected boundary winds nontrivially around `π a` meets the fibre `π⁻¹(π a)`
(a line through `a` when `π` is onto). For a Morrey disk the trace is a
weakly monotone degree `±1` reparametrization of the prescribed loop, so the
winding of the loop itself suffices. This is the crossing step "a curve
linked with `∂Γ` must cross `Γ`" of CM Prop. I.0.16 for straight segments.

The planar argument is the first half of the proof of
`disk_map_contains_filled_circle` (FilledDiskBoundaryWinding), with the
standard circle replaced by any boundary loop of nonzero degree; it reuses
`orientationBlend`, `planeOrientationDirection`, `orientationCircle_degree_const`,
`HasOrientationCircleDegree.family/unique/comp` (PlaneOrientationCircleDegree,
PlaneOrientationCircleHomotopy, PlaneCircleWinding) and `DiskWeakJordanTrace`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- A disk map whose boundary loop winds a nonzero number of times around a
point covers that point. -/
theorem tube_disk_covers_winding_point (u : C(closedBall (0:ℂ) 1,ℂ))
    (b : C(OrientationCircle,closedBall (0:ℂ) 1)) {y : ℂ} {n : ℤ} (hn : n≠0)
    (degree : HasOrientationCircleDegree (fun a => planeOrientationDirection (u (b a)-y)) n) :
    y∈range u := by
  by_contra miss
  let D := closedBall (0:ℂ) 1
  let o : D := ⟨0,mem_closedBall_self zero_le_one⟩
  let v (t : ℝ × OrientationCircle) := orientationBlend t.1 • (b t.2).1
  have cv : Continuous v := (orientationBlend_continuous.comp continuous_fst).smul
    ((continuous_subtype_val.comp b.continuous).comp continuous_snd)
  have into (t : ℝ × OrientationCircle) : v t∈D := by
    have hb : ‖(b t.2).1‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using (b t.2).2
    change v t∈closedBall (0:ℂ) 1
    rw [mem_closedBall,dist_zero_right]
    rw [show v t=orientationBlend t.1 • (b t.2).1 from rfl,norm_smul,
      Real.norm_of_nonneg (orientationBlend_mem _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (orientationBlend_mem _).2).trans hb
  let A (t : ℝ × OrientationCircle) : D := ⟨v t,into t⟩
  have ca : Continuous A := cv.subtype_mk _
  have zero (a : OrientationCircle) : A (0,a)=o :=
    Subtype.ext (by simp [A,v,o,orientationBlend_zero])
  have endpt (a : OrientationCircle) : A (1,a)=b a :=
    Subtype.ext (by simp [A,v,orientationBlend_one])
  let K (t : ℝ × OrientationCircle) := planeOrientationDirection (u (A t)-y)
  have ck : Continuous K := continuous_iff_continuousAt.mpr fun t =>
    (planeOrientationDirection_continuousAt (sub_ne_zero.mpr (fun e => miss ⟨A t,e⟩))).comp
      (f := fun x => u (A x)-y) ((u.continuous.comp ca).sub continuous_const).continuousAt
  have start : HasOrientationCircleDegree (fun a => K (0,a)) 0 := by
    simpa only [K,zero] using orientationCircle_degree_const (planeOrientationDirection (u o-y))
  have vanishes :
      HasOrientationCircleDegree (fun a => planeOrientationDirection (u (b a)-y)) 0 := by
    simpa only [K,endpt] using start.family (t:=1) ck
  exact hn (degree.unique vanishes)

/-- A loop which stays closer to a round circle around `y` than its radius
has degree one around `y` (straight-line homotopy to the circle). -/
theorem tube_degree_of_near_circle {u : OrientationCircle → ℂ} (hu : Continuous u) {y : ℂ}
    {R : ℝ} (hR : 0<R) (near : ∀ a,‖u a-y-R•orientationRay a‖<R) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (u a-y)) 1 := by
  let w (t : ℝ × OrientationCircle) :=
    R•orientationRay t.2+orientationBlend t.1•(u t.2-y-R•orientationRay t.2)
  have cw : Continuous w := by
    have c1 := orientationRay_continuous
    have c2 := orientationBlend_continuous
    show Continuous fun t : ℝ × OrientationCircle =>
      R•orientationRay t.2+orientationBlend t.1•(u t.2-y-R•orientationRay t.2)
    fun_prop
  have nz (t : ℝ × OrientationCircle) : w t≠0 := by
    intro h
    have h1 : ‖R•orientationRay t.2‖=R := by
      rw [norm_smul,orientationRay_norm,mul_one,Real.norm_of_nonneg hR.le]
    have h2 : ‖orientationBlend t.1•(u t.2-y-R•orientationRay t.2)‖<R := by
      rw [norm_smul,Real.norm_of_nonneg (orientationBlend_mem _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (orientationBlend_mem _).2).trans_lt (near t.2)
    have h3 := add_eq_zero_iff_eq_neg.mp h
    rw [h3,norm_neg] at h1
    linarith
  have ch : Continuous (fun t => planeOrientationDirection (w t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (planeOrientationDirection_continuousAt (nz t)).comp cw.continuousAt
  have e0 : ∀ a,w (0,a)=R•orientationRay a := fun a => by
    simp only [w,orientationBlend_zero,zero_smul,add_zero]
  have e1 : ∀ a,w (1,a)=u a-y := fun a => by
    simp only [w,orientationBlend_one,one_smul]
    abel
  have start : HasOrientationCircleDegree (fun a => planeOrientationDirection (w (0,a))) 1 := by
    have hid : (fun a => planeOrientationDirection (w (0,a)))=id :=
      funext fun a => by rw [e0,planeOrientationDirection_scaled_ray hR]; rfl
    rw [hid]
    exact orientationCircle_degree_id
  have := start.family (t:=1) ch
  simpa only [e1] using this

/-- A disk in space whose projected boundary loop winds a nonzero number of
times around the projection of `a` meets the fibre of the projection
through `a`. -/
theorem tube_disk_meets_fiber (Q : C(closedBall (0:ℂ) 1,𝔼))
    (b : C(OrientationCircle,closedBall (0:ℂ) 1)) (π : 𝔼 →L[ℝ] ℂ) (a : 𝔼) {n : ℤ} (hn : n≠0)
    (degree : HasOrientationCircleDegree
      (fun θ => planeOrientationDirection (π (Q (b θ))-π a)) n) :
    ∃ z,π (Q z)=π a := by
  obtain ⟨z,hz⟩ := tube_disk_covers_winding_point
    ⟨fun z => π (Q z),π.continuous.comp Q.continuous⟩ b hn degree
  exact ⟨z,hz⟩

/-- A weakly monotone once-around reparametrization of the circle has
degree `±1`. -/
theorem tube_weaklyMonotone_degree {σ : C(loopCircle,loopCircle)} (h : IsWeaklyMonotoneOnce σ) :
    HasOrientationCircleDegree σ 1 ∨ HasOrientationCircleDegree σ (-1) := by
  obtain ⟨ψ,cont,lift,mono|anti⟩ := h
  · exact Or.inl ⟨ψ,cont,lift,fun x => by rw [mono.2 x]; push_cast; ring⟩
  · exact Or.inr ⟨ψ,cont,lift,fun x => by rw [anti.2 x]; push_cast; ring⟩

/-- A Morrey disk spanning a loop whose projection winds a nonzero number of
times around the projection of `a` meets the fibre through `a`. -/
theorem tube_morrey_disk_meets_fiber {U : TopologicalSpace.Opens 𝔼}
    {g : SmoothRiemannianMetric 𝓘(ℝ,𝔼) U} {γ : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk g γ q) (π : 𝔼 →L[ℝ] ℂ) (a : 𝔼) {n : ℤ} (hn : n≠0)
    (degree : HasOrientationCircleDegree
      (fun θ => planeOrientationDirection (π (γ θ : 𝔼)-π a)) n) :
    ∃ z : closedDisk,π (q z : 𝔼)=π a := by
  obtain ⟨σ,mono,trace⟩ := hq.trace
  have value : ∀ θ,q (diskBoundary θ)=γ (σ θ) := fun θ =>
    congrArg (fun F : freeLoop U => F θ) trace
  have composite : ∀ m : ℤ,HasOrientationCircleDegree σ m →
      HasOrientationCircleDegree
        (fun θ => planeOrientationDirection (π (q (diskBoundary θ) : 𝔼)-π a)) (n*m) := by
    intro m hm
    have := degree.comp hm
    simpa only [Function.comp_def,value] using this
  let Q : C(closedBall (0:ℂ) 1,𝔼) := ⟨fun z => (q z : 𝔼),continuous_subtype_val.comp q.continuous⟩
  rcases tube_weaklyMonotone_degree mono with h|h
  · exact tube_disk_meets_fiber Q diskBoundary π a (by simpa using hn) (composite 1 h)
  · exact tube_disk_meets_fiber Q diskBoundary π a (by simpa using hn) (composite (-1) h)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_disk_covers_winding_point
#print axioms TwoAxisHelicoid.tube_degree_of_near_circle
#print axioms TwoAxisHelicoid.tube_disk_meets_fiber
#print axioms TwoAxisHelicoid.tube_weaklyMonotone_degree
#print axioms TwoAxisHelicoid.tube_morrey_disk_meets_fiber
