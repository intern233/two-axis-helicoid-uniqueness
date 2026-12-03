import TwoAxisHelicoid.PaperHalfRectangleMaximum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Metric Complex Bornology
open scoped Topology Interval

/-- Finite Dirichlet energy, openness and decay on the two ends of a single
boundary line force uniform decay throughout the half-plane. The parameter
itself need only be real C¹. -/
theorem half_plane_energy_boundary_decay {f : ℂ → ℂ} {R : ℝ}
    (sm : ∀ z ∈ halfRectTail R, ContDiffAt ℝ 1 f z)
    (energy : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (halfRectTail R))
    (op : ∀ z : ℂ, 0 < z.re → R < halfRectRadius z → 𝓝 (f z) ≤ Filter.map f (𝓝 z))
    (edge : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T < |t| → ‖f (⟨0,t⟩ : ℂ)‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ z : ℂ, 0 ≤ z.re → L < halfRectRadius z → ‖f z‖ < ε := by
  intro ε ep
  have p4 : 0 < ε / 4 := by positivity
  obtain ⟨T,et⟩ := edge (ε/4) p4
  have cut (A : ℝ) : ∃ r : ℝ, max A (max R T) < r ∧ 0 < r ∧
      ∀ z : ℂ, 0 ≤ z.re → halfRectRadius z = r → ‖f z‖ ≤ 3 * ε / 4 := by
    obtain ⟨r,ra,rp,small⟩ := far_rectangle_small_image sm energy (max A (max R T)) p4
    have rt : T < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ra
    let t : ℂ := ⟨0,r⟩
    have tr : halfRectRadius t = r := by simp [t,halfRectRadius,abs_of_pos rp,rp.le]
    have a := small t le_rfl tr
    have b := et r (by rwa [abs_of_pos rp])
    have center := dist_triangle (f (r:ℂ)) (f t) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (f (r:ℂ)) (f t)] at center
    refine ⟨r,ra,rp,?_⟩
    intro z hz hs
    have sz := small z hz hs
    have wz := dist_triangle (f z) (f (r:ℂ)) 0
    rw [dist_zero_right, dist_zero_right] at wz
    change ‖f t‖ < _ at b
    linarith
  obtain ⟨a,aa,ap,smallA⟩ := cut 0
  have ar : R < a := ((le_max_left R T).trans (le_max_right _ _)).trans_lt aa
  have at' : T < a := ((le_max_right R T).trans (le_max_right _ _)).trans_lt aa
  refine ⟨a,?_⟩
  intro z rz az
  obtain ⟨b,br,_,smallB⟩ := cut (halfRectRadius z)
  have zb := (le_max_left _ _).trans_lt br
  have inside := half_rectangle_shell_maximum (a:=a) (b:=b) (K:=3*ε/4) (by positivity)
    (fun q hq aq _ => (sm q ⟨hq,ar.trans_le aq⟩).continuousAt)
    (fun q pq aq _ => op q pq (ar.trans aq)) (w:=z)
  have le : ‖f z‖ ≤ 3 * ε / 4 := by
    apply inside _ rz az.le zb.le
    intro w hw wa _ sides
    rcases sides with seam|ia|ib
    · have rabs : halfRectRadius w = |w.im| := by simp [halfRectRadius,seam]
      have same : (⟨0,w.im⟩ : ℂ) = w := Complex.ext seam.symm rfl
      have bound := et w.im (at'.trans_le (wa.trans_eq rabs))
      rw [same] at bound
      linarith
    · exact smallA _ hw ia
    · exact smallB _ hw ib
  linarith

end TwoAxisHelicoid.Paper
