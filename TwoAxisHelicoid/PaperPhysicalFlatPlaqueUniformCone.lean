import TwoAxisHelicoid.PaperActualFlatSingularPlaqueCoversPlaneDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology RealInnerProductSpace
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
variable {A:BlowdownRegularAtlas s a l S L} {o n:E3} {r:ℝ}

/-- Uniform transversality to the actual common normal follows by projecting
a singular point orthogonally onto the planar plaque and using the forbidden
ball at the physical projection. Both constants are independent of frame. -/
theorem RawSingularCenteredGraph.singular_cone_in_the_common_normal
    (Q:RawSingularCenteredGraph A o r) (rp:0<r) (un:‖n‖=1)
    (flat : ∀ z∈ball (0:ℂ) r, inner ℝ n (coordinateToEuclidean (Q.position z))=inner ℝ n o)
    {α J K:ℝ} (ap:0<α) (jp:0<J) (kp:0<K)
    (hor:∀ w:E3,‖Q.basePoint w‖≤J*dist w o)
    (size:∀ z∈ball (0:ℂ) r,dist (coordinateToEuclidean (Q.position z)) o≤K*‖z‖)
    (voids:∀ z∈ball (0:ℂ) r \ {0},Disjoint (ball (coordinateToEuclidean (Q.position z)) (α*‖z‖)) S)
    (y:E3) (ys:y∈S) (close:2*J*dist y o<r) :
    dist y o≤(1+K/α)*|inner ℝ n (y-o)| := by
  let t := inner ℝ n (y-o)
  let w := y-t • n
  have nn : inner ℝ n n=1 := by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have level : inner ℝ n w=inner ℝ n o := by
    rw [show w=y-t • n from rfl,inner_sub_right,real_inner_smul_right,nn,mul_one]
    dsimp [t];rw [inner_sub_right];ring
  have vert : dist y w = |t| := by
    rw [dist_eq_norm,show y-w=t • n by dsimp [w];abel,norm_smul,Real.norm_eq_abs,un,mul_one]
  have ts : |t|≤dist y o := by simpa only [t,dist_eq_norm,un,one_mul] using abs_real_inner_le_norm n (y-o)
  have wd : dist w o ≤ 2*dist y o := by
    have k := dist_triangle w y o
    rw [dist_comm w y,vert] at k
    linarith
  let z := Q.basePoint w
  have inside : z ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff]
    exact (hor w).trans_lt (lt_of_le_of_lt ((mul_le_mul_of_nonneg_left wd jp.le).trans_eq (by ring)) close)
  have eq := Q.flat_plaque_contains_projected_point rp un flat w level inside
  have lower : α*‖z‖≤|t| := by
    by_cases zz:z=0
    · rw [zz,norm_zero,mul_zero]; exact abs_nonneg _
    · by_contra! bad
      exact Set.disjoint_left.mp (voids z ⟨inside,zz⟩)
        (show y∈ball (coordinateToEuclidean (Q.position z)) (α*‖z‖) from by
          change dist y (coordinateToEuclidean (Q.position z))<_
          rw [eq,vert];exact bad) ys
  have normz : ‖z‖≤|t|/α := (le_div_iff₀ ap).mpr (by linarith)
  have bound := size z inside
  rw [eq] at bound
  calc
    _ ≤ dist y w+dist w o := dist_triangle y w o
    _ ≤ |t|+K*‖z‖ := by rw [vert]; gcongr
    _ ≤ |t|+K*(|t|/α) := by gcongr
    _ = (1+K/α)*|t| := by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.singular_cone_in_the_common_normal
