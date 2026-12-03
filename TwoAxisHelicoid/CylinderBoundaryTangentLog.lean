import TwoAxisHelicoid.PositiveCapDirectionLog
import TwoAxisHelicoid.FourEdgeLogExtension

namespace TwoAxisHelicoid
open Complex Set Topology
open scoped InnerProductSpace unitInterval

/-- The two cap curves are embedded arcs in horizontal disks. The side
points are distinct on the same circle at each height, and each side
direction is transverse to that circle with the corresponding sign.
These boundary data give one continuous logarithm of the horizontal
tangent all the way around the cylinder boundary. -/
theorem cylinder_boundary_direction_field_log (g : Bool → ℝ → ℂ)
    (smooth : ∀ i, ContDiff ℝ 1 (g i)) (embedded : ∀ i, InjOn (g i) (Icc (0:ℝ) 1))
    (regular : ∀ i s, s∈Icc (0:ℝ) 1 → deriv (g i) s≠0)
    (disk : ∀ i s, s∈Icc (0:ℝ) 1 → ‖g i s‖≤‖g i 0‖ ∧ ‖g i s‖≤‖g i 1‖)
    (T : Bool → C(I,ℂ)) (positiveSpeed : ∀ i s, ∃ r : ℝ, 0<r ∧ T i s=(r:ℂ)*deriv (g i) (s:ℝ))
    (enters : ∀ i, 0<⟪-g i 0,deriv (g i) 0⟫_ℝ) (exits : ∀ i, 0<⟪g i 1,deriv (g i) 1⟫_ℝ)
    (p q v w : C(I,ℂ)) (circle : ∀ y, ‖p y‖=‖q y‖) (separate : ∀ y, p y≠q y)
    (bottom : p 0=g false 0 ∧ q 0=g false 1 ∧ v 0=T false 0 ∧ w 0=T false 1)
    (top : p 1=g true 0 ∧ q 1=g true 1 ∧ v 1=T true 0 ∧ w 1=T true 1)
    (side : ∀ y, 0<⟪-p y,v y⟫_ℝ ∧ 0<⟪q y,w y⟫_ℝ) :
    ∃ F : C(I × I,ℂ),
      (∀ s, exp (F (s,0))=T false s ∧ exp (F (s,1))=T true s) ∧
      ∀ y, exp (F (0,y))=v y ∧ exp (F (1,y))=w y := by
  let c : C(I,ℂ) := q-p
  have nc (y : I) : c y≠0 := sub_ne_zero.mpr (separate y).symm
  have c0 : c 0=g false 1-g false 0 := congrArg₂ (·-·) bottom.2.1 bottom.1
  have c1 : c 1=g true 1-g true 0 := congrArg₂ (·-·) top.2.1 top.1
  have inward (y : I) : 0<⟪-p y,c y⟫_ℝ := by
    change 0<⟪-p y,q y-p y⟫_ℝ
    rw [show q y-p y= -(p y-q y) from (neg_sub _ _).symm,inner_neg_left,inner_neg_right,neg_neg]
    exact disk_chord_radial_pos (circle y).ge (separate y)
  have outward (y : I) : 0<⟪q y,c y⟫_ℝ := disk_chord_radial_pos (circle y).le (separate y).symm
  have vl (y : I) : v y/c y∈slitPlane := relative_direction_in_slit (side y).1 (inward y)
  have wl (y : I) : w y/c y∈slitPlane := relative_direction_in_slit (side y).2 (outward y)
  let L : C(I,ℂ) := ⟨fun y => log (v y/c y),continuous_iff_continuousAt.mpr fun y =>
    (continuousAt_clog (vl y)).comp_of_eq (v.continuous.div c.continuous nc).continuousAt rfl⟩
  let R : C(I,ℂ) := ⟨fun y => log (w y/c y),continuous_iff_continuousAt.mpr fun y =>
    (continuousAt_clog (wl y)).comp_of_eq (w.continuous.div c.continuous nc).continuousAt rfl⟩
  obtain ⟨B,be,bl,br⟩ := positive_disk_cap_direction_log (smooth false) (embedded false) (regular false)
    (disk false) (enters false) (exits false) (T false) (positiveSpeed false)
  obtain ⟨U,te,tl,tr⟩ := positive_disk_cap_direction_log (smooth true) (embedded true) (regular true)
    (disk true) (enters true) (exits true) (T true) (positiveSpeed true)
  have N := four_edge_log_extension B U L R
    (by simpa only [L,bottom.2.2.1,c0,ContinuousMap.coe_mk] using bl)
    (by simpa only [R,bottom.2.2.2,c0,ContinuousMap.coe_mk] using br)
    (by simpa only [L,top.2.2.1,c1,ContinuousMap.coe_mk] using tl)
    (by simpa only [R,top.2.2.2,c1,ContinuousMap.coe_mk] using tr)
  obtain ⟨K,horiz,vert⟩ := N
  obtain ⟨k,lifts⟩ := interval_chord_log c nc
  let F : C(I × I,ℂ) := ⟨fun z => K z+k z.2,K.continuous.add (k.continuous.comp continuous_snd)⟩
  have evaluate (x y : I) : exp (F (x,y))=exp (K (x,y))*c y := (exp_add _ _).trans (congrArg _ (lifts y))
  refine ⟨F,fun s => ?_,fun y => ?_⟩
  · have bh : exp (B s)=T false s/c 0 := by rw [c0]; exact be s
    have th : exp (U s)=T true s/c 1 := by rw [c1]; exact te s
    rw [evaluate,evaluate,(horiz s).1,(horiz s).2,bh,th,div_mul_cancel₀ _ (nc 0),div_mul_cancel₀ _ (nc 1)]
    exact ⟨rfl,rfl⟩
  · have lv : exp (L y)=v y/c y := exp_log (slitPlane_ne_zero (vl y))
    have rv : exp (R y)=w y/c y := exp_log (slitPlane_ne_zero (wl y))
    rw [evaluate,evaluate,(vert y).1,(vert y).2,lv,rv,div_mul_cancel₀ _ (nc y),div_mul_cancel₀ _ (nc y)]
    exact ⟨rfl,rfl⟩

/-- Specialization to the actual cap velocities at their given parametrization speeds. -/
theorem cylinder_boundary_tangent_log (g : Bool → ℝ → ℂ)
    (smooth : ∀ i, ContDiff ℝ 1 (g i)) (embedded : ∀ i, InjOn (g i) (Icc (0:ℝ) 1))
    (regular : ∀ i s, s∈Icc (0:ℝ) 1 → deriv (g i) s≠0)
    (disk : ∀ i s, s∈Icc (0:ℝ) 1 → ‖g i s‖≤‖g i 0‖ ∧ ‖g i s‖≤‖g i 1‖)
    (p q v w : C(I,ℂ)) (circle : ∀ y, ‖p y‖=‖q y‖) (separate : ∀ y, p y≠q y)
    (bottom : p 0=g false 0 ∧ q 0=g false 1 ∧ v 0=deriv (g false) 0 ∧ w 0=deriv (g false) 1)
    (top : p 1=g true 0 ∧ q 1=g true 1 ∧ v 1=deriv (g true) 0 ∧ w 1=deriv (g true) 1)
    (side : ∀ y, 0<⟪-p y,v y⟫_ℝ ∧ 0<⟪q y,w y⟫_ℝ) :
    ∃ F : C(I × I,ℂ),
      (∀ s, exp (F (s,0))=deriv (g false) (s:ℝ) ∧ exp (F (s,1))=deriv (g true) (s:ℝ)) ∧
      ∀ y, exp (F (0,y))=v y ∧ exp (F (1,y))=w y := by
  let T (i : Bool) : C(I,ℂ) := ⟨fun s => deriv (g i) (s:ℝ),
    (smooth i).continuous_deriv_one.comp continuous_subtype_val⟩
  have initial := side 0
  rw [bottom.1,bottom.2.1,bottom.2.2.1,bottom.2.2.2] at initial
  have final := side 1
  rw [top.1,top.2.1,top.2.2.1,top.2.2.2] at final
  have ends (i : Bool) : 0<⟪-g i 0,deriv (g i) 0⟫_ℝ ∧ 0<⟪g i 1,deriv (g i) 1⟫_ℝ := by
    cases i
    · exact initial
    · exact final
  exact cylinder_boundary_direction_field_log g smooth embedded regular disk T
    (fun i s => ⟨1,zero_lt_one,by simp [T]⟩) (fun i => (ends i).1) (fun i => (ends i).2)
    p q v w circle separate bottom top side

end TwoAxisHelicoid
