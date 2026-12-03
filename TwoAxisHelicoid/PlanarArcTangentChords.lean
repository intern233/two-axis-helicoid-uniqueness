import TwoAxisHelicoid.RegularPlanarTurning
import Mathlib.Analysis.InnerProductSpace.Basic

namespace TwoAxisHelicoid
open Set Complex Topology
open scoped InnerProductSpace RealInnerProductSpace Topology unitInterval

/-- A nontrivial chord directed toward a farthest point in a Euclidean
disk has positive outward radial component at that endpoint. -/
theorem disk_chord_radial_pos {p q : ℂ} (smaller : ‖q‖≤‖p‖) (different : p≠q) :
    0<⟪p,p-q⟫_ℝ := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  have sq : 0<‖p-q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr different))
  rw [norm_sub_sq_real] at sq
  nlinarith [sq_nonneg (‖p‖-‖q‖),mul_nonneg (sub_nonneg.mpr smaller) (add_nonneg (norm_nonneg p) (norm_nonneg q))]

/-- A regular embedded planar arc inside a disk has a nonvanishing homotopy
from its actual tangent to its endpoint chord. At transverse boundary
endpoints the entire homotopy remains in the appropriate radial half-plane. -/
theorem embedded_disk_arc_tangent_chord {γ : ℝ → ℂ}
    (smooth : ContDiff ℝ 1 γ) (one : InjOn γ (Icc (0:ℝ) 1))
    (regular : ∀ s∈Icc (0:ℝ) 1, deriv γ s≠0)
    (disk : ∀ s∈Icc (0:ℝ) 1, ‖γ s‖≤‖γ 0‖ ∧ ‖γ s‖≤‖γ 1‖)
    (enters : 0<⟪-γ 0,deriv γ 0⟫_ℝ) (exits : 0<⟪γ 1,deriv γ 1⟫_ℝ) :
    ∃ D : I × I → ℂ, Continuous D ∧ (∀ x, D x≠0) ∧
      (∀ s, D (s,0)=deriv γ (s:ℝ)) ∧ (∀ s, D (s,1)=γ 1-γ 0) ∧
      ∀ r, 0<⟪-γ 0,D (0,r)⟫_ℝ ∧ 0<⟪γ 1,D (1,r)⟫_ℝ := by
  let a (s r : I) := (1-(r:ℝ))*(s:ℝ)
  let D (x : I × I) := planarMeanVelocity γ (a x.1 x.2) x.2
  have coord : Continuous (fun x : I × I => a x.1 x.2) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)
  have cd : Continuous D := (planarMeanVelocity_continuous smooth).comp (coord.prodMk (continuous_subtype_val.comp continuous_snd))
  have endpoints (s r : I) : a s r∈Icc (0:ℝ) 1 ∧ a s r+(r:ℝ)∈Icc (0:ℝ) 1 := by
    have pos : 0≤a s r := mul_nonneg (sub_nonneg.mpr r.2.2) s.2.1
    have bound : a s r+(r:ℝ)≤1 := by
      dsimp [a]
      nlinarith [mul_nonneg (sub_nonneg.mpr r.2.2) (sub_nonneg.mpr s.2.2)]
    exact ⟨⟨pos,by linarith [r.2.1]⟩,add_nonneg pos r.2.1,bound⟩
  have chord (s r : I) : (r:ℝ) • D (s,r)=γ (a s r+(r:ℝ))-γ (a s r) := planarMeanVelocity_chord smooth _ _
  have start (s : I) : D (s,0)=deriv γ (s:ℝ) := by simp [D,a,planarMeanVelocity_zero]
  have finish (s : I) : D (s,1)=γ 1-γ 0 := by simpa [a] using chord s 1
  have non (x : I × I) : D x≠0 := by
    obtain ⟨s,r⟩ := x
    by_cases zero : r=0
    · subst r
      rw [start]
      exact regular s s.2
    · have nz : (r:ℝ)≠0 := fun e => zero (Subtype.ext e)
      intro vanishes
      have eq := chord s r
      rw [vanishes,smul_zero] at eq
      have same := one (endpoints s r).2 (endpoints s r).1 (sub_eq_zero.mp eq.symm)
      exact nz (by linarith)
  refine ⟨D,cd,non,start,finish,?_⟩
  intro r
  by_cases zero : r=0
  · subst r
    simpa only [start,show ((0:unitInterval):ℝ)=0 from rfl,show ((1:unitInterval):ℝ)=1 from rfl] using And.intro enters exits
  have rp : 0<(r:ℝ) := lt_of_le_of_ne r.2.1 (fun e => zero (Subtype.ext e.symm))
  have zo : (0:ℝ)∈Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have oneIn : (1:ℝ)∈Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have rIn : 1-(r:ℝ)∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr r.2.2,by linarith [r.2.1]⟩
  have left : (r:ℝ) • D (0,r)=γ r-γ 0 := by simpa [a] using chord 0 r
  have right : (r:ℝ) • D (1,r)=γ 1-γ (1-(r:ℝ)) := by simpa [a] using chord 1 r
  have entry := disk_chord_radial_pos (disk r r.2).1 (fun eq => rp.ne (one zo r.2 eq))
  have exit := disk_chord_radial_pos (disk _ rIn).2 (fun eq => by have u := one oneIn rIn eq; linarith)
  have dir : 0<⟪-γ 0,γ r-γ 0⟫_ℝ := by
    rw [show γ r-γ 0= -(γ 0-γ r) from (neg_sub _ _).symm,inner_neg_left,inner_neg_right,neg_neg]
    exact entry
  rw [←left,real_inner_smul_right] at dir
  rw [←right,real_inner_smul_right] at exit
  exact ⟨pos_of_mul_pos_right dir rp.le,pos_of_mul_pos_right exit rp.le⟩

end TwoAxisHelicoid
