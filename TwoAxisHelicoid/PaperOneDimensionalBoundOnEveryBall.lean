import TwoAxisHelicoid.PaperSingularLengthThroughOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology MeasureTheory RealInnerProductSpace NNReal ENNReal

/-- The short-secant estimate and its inverse persist on every ball far
enough from the origin. The complementary larger balls lie in a controlled
multiple of an origin-centered ball. This gives a global upper length bound. -/
theorem uniform_height_cone_bounds_length_on_every_ball
    {S:Set E3} {n:E3} (un:‖n‖=1) {δ B:ℝ} (dp:0<δ) (bp:0<B)
    (cone:∀ o∈S,o≠0 → ∀ y∈S,dist y o<δ*‖o‖ → dist y o≤B*|inner ℝ n (y-o)|) :
    ∃ C:ℝ,0<C ∧ ∀ (z:E3) (R:ℝ),0<R →
      μH[1] (S∩closedBall z R) ≤ ENNReal.ofReal (C*R) := by
  obtain ⟨A,ap,ann⟩:=uniform_height_cone_implies_linear_annular_hausdorff_length un dp bp cone
  let K:=2+2/δ
  have kp:0<K:=by dsimp [K];positivity
  let C:=max ((2*A)*K) (2*B)
  refine ⟨C,lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) ap) kp) (le_max_left _ _),?_⟩
  intro z R rp
  by_cases far : ‖z‖ ≤ (1+2/δ)*R
  · have within : S∩closedBall z R ⊆ S∩closedBall (0:E3) (K*R) := by
      rintro x ⟨sx,hx⟩
      refine ⟨sx,?_⟩
      have tri:=dist_triangle x z 0
      rw [dist_zero_right,dist_zero_right] at tri
      change dist x z ≤ R at hx
      rw [mem_closedBall,dist_zero_right]
      dsimp [K];linarith
    apply (measure_mono within).trans
    apply (linear_annular_hausdorff_length_extends_through_origin ap ann (K*R) (mul_pos kp rp)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) rp.le
  · let h:=innerSL ℝ n
    let U:=S∩closedBall z R
    have b:=hausdorff_length_bound_from_height (U:=U) h ⟨B,bp.le⟩ (h z-R) (h z+R) (by
      rintro x ⟨_,hx⟩
      have k:=abs_real_inner_le_norm n (x-z)
      rw [un,one_mul,inner_sub_right,←dist_eq_norm] at k
      change h z-R≤h x ∧ h x≤h z+R
      change |h x-h z|≤dist x z at k
      constructor <;> linarith [(abs_le.mp (k.trans hx)).1,(abs_le.mp (k.trans hx)).2]) (by
      rintro x ⟨xs,hx⟩ y ⟨ys,hy⟩
      have diff:=dist_triangle z x 0
      rw [dist_zero_right,dist_zero_right,dist_comm z x] at diff
      have gap : (2/δ)*R < ‖x‖ := by
        change dist x z≤R at hx
        linarith only [lt_of_not_ge far,diff,hx]
      have xp : 0<‖x‖ := (by positivity : 0<(2/δ)*R).trans gap
      have two : 2*R<δ*‖x‖ := by
        have k:=mul_lt_mul_of_pos_left gap dp
        rwa [show δ*(2/δ*R)=2*R by field_simp] at k
      have near:=dist_triangle y z x
      rw [dist_comm z x] at near
      change dist x z ≤ R at hx
      change dist y z ≤ R at hy
      have bnd:=cone x xs (norm_pos_iff.mp xp) y ys
        (show dist y x<δ*‖x‖ from by linarith only [near,hx,hy,two])
      rw [dist_comm x y,Real.dist_eq,abs_sub_comm]
      change dist y x≤B*|inner ℝ n y-inner ℝ n x|
      rwa [inner_sub_right] at bnd)
    rw [show h z+R-(h z-R)=2*R by ring] at b
    apply b.trans
    calc
      _ = ENNReal.ofReal (B*(2*R)) := by rw [ENNReal.ofReal_mul bp.le,ENNReal.ofReal_eq_coe_nnreal bp.le];rfl
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show B*(2*R)=(2*B)*R by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) rp.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_height_cone_bounds_length_on_every_ball
