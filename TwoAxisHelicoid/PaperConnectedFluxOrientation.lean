import TwoAxisHelicoid.PaperPhysicalLogGraphFirstForm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology

/-- A nondegenerate signed area factor on one connected sheet fixes a
single conormal orientation simultaneously at every point. -/
theorem common_log_graph_flux_orientation {M:Type*}[TopologicalSpace M]{U:Set M}
    (conn:IsPreconnected U)(j S W ux uy vx vy:M→ℝ)(cj:ContinuousOn j U)
    (pos:∀z∈U,0<S z)
    (laws:∀z∈U,j z≠0 ∧ |j z|=S z*W z ∧ j z*vx z= -S z*uy z ∧ j z*vy z=S z*ux z):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z∈U,W z*vx z= -σ*uy z ∧ W z*vy z=σ*ux z:=by
  have branch:(∀z∈U,0<j z) ∨ ∀z∈U,j z<0:=by
    by_cases any:∃x∈U,0<j x
    · obtain ⟨x,hx,px⟩:=any
      left
      intro y hy
      by_contra bad
      obtain ⟨z,hz,eq⟩:=conn.intermediate_value hy hx cj (show (0:ℝ)∈Icc (j y) (j x) from ⟨le_of_not_gt bad,px.le⟩)
      exact (laws z hz).1 eq
    · right
      intro y hy
      exact lt_of_le_of_ne (le_of_not_gt (fun h=>any ⟨y,hy,h⟩)) (laws y hy).1
  rcases branch with up|down
  · refine ⟨1,Or.inl rfl,?_⟩
    intro z hz
    obtain ⟨_,area,fx,fy⟩:=laws z hz
    rw [abs_of_pos (up z hz)] at area
    rw [area] at fx fy
    constructor
    · apply mul_left_cancel₀ (pos z hz).ne'
      linear_combination fx
    · apply mul_left_cancel₀ (pos z hz).ne'
      linear_combination fy
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro z hz
    obtain ⟨_,area,fx,fy⟩:=laws z hz
    rw [abs_of_neg (down z hz)] at area
    have eq:j z= -(S z*W z):=by linarith
    rw [eq] at fx fy
    constructor
    · apply mul_left_cancel₀ (pos z hz).ne'
      linear_combination -fx
    · apply mul_left_cancel₀ (pos z hz).ne'
      linear_combination -fy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.common_log_graph_flux_orientation
