import TwoAxisHelicoid.PaperPointedProjectionDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

/-- Failure of a prescribed inverse radius produces a maximal disk carrying
the original inverse, on whose entire closed disk no continuous inverse exists. -/
theorem maximal_pointed_projection_disk {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : X → ℂ} (hf : IsLocalHomeomorph F) (p : X) {R : ℝ}
    (fail : ¬ Nonempty (PointedProjectionDisk F p R)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ L : PointedProjectionDisk F p r,
      (∀ s, r < s → ¬ Nonempty (PointedProjectionDisk F p s)) ∧
      ¬ ∃ g : ℂ → X, ContinuousOn g (closedBall (F p) r) ∧
        (∀ z ∈ closedBall (F p) r, F (g z) = z) ∧ EqOn g L.lift (ball (F p) r) := by
  classical
  let S : Set ℝ := {s | Nonempty (PointedProjectionDisk F p s)}
  obtain ⟨r₀,h₀,l₀⟩ := PointedProjectionDisk.exists_small hf p
  have nS : S.Nonempty := ⟨r₀,l₀⟩
  have upper : R ∈ upperBounds S := by
    intro s hs
    by_contra! lt
    exact fail ⟨(Classical.choice hs).restrict lt.le⟩
  let r := sSup S
  have pos : 0 < r := h₀.trans_le (le_csSup ⟨R,upper⟩ l₀)
  have rR : r ≤ R := csSup_le nS upper
  have pick (z : ℂ) (hz : z ∈ ball (F p) r) :
      ∃ s ∈ S, dist z (F p) < s := exists_lt_of_lt_csSup nS hz
  let lift (z : ℂ) : X := if hz : z ∈ ball (F p) r then
    (Classical.choice (Classical.choose_spec (pick z hz)).1).lift z else p
  have same {s : ℝ} (hs : s ∈ S) (K : PointedProjectionDisk F p s) :
      EqOn lift K.lift (ball (F p) s) := by
    intro z hz
    have hzr : z ∈ ball (F p) r := ball_subset_ball (le_csSup ⟨R,upper⟩ hs) hz
    let t := Classical.choose (pick z hzr)
    have sel := Classical.choose_spec (pick z hzr)
    let J : PointedProjectionDisk F p t := Classical.choice sel.1
    change lift z = K.lift z
    rw [show lift z = J.lift z by simp only [lift,dite_eq_left hzr]; rfl]
    rcases le_total s t with h | h
    · exact (K.agree hf J ((dist_nonneg (x:=z) (y:=F p)).trans_lt hz) h hz).symm
    · exact J.agree hf K (dist_nonneg.trans_lt sel.2) h sel.2
  have cover (z : ℂ) (hz : z ∈ ball (F p) r) :
      ∃ s : ℝ, ∃ K : PointedProjectionDisk F p s, z ∈ ball (F p) s ∧ EqOn lift K.lift (ball (F p) s) := by
    obtain ⟨s,hs,hz⟩ := pick z hz
    exact ⟨s,Classical.choice hs,hz,same hs _⟩
  have L : PointedProjectionDisk F p r := {
    lift := lift
    continuousOn := by
      intro z hz
      obtain ⟨s,K,hin,ag⟩ := cover z hz
      apply ContinuousAt.continuousWithinAt
      exact ((K.continuousOn.continuousAt (isOpen_ball.mem_nhds hin)).congr
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hin) ag).symm)
    right_inv := by
      intro z hz
      obtain ⟨s,K,hin,ag⟩ := cover z hz
      rw [ag hin,K.right_inv z hin]
    center := (same l₀ (Classical.choice l₀) (mem_ball_self h₀)).trans (Classical.choice l₀).center }
  have high (s : ℝ) (h : r < s) (hs : Nonempty (PointedProjectionDisk F p s)) : False :=
    (not_le_of_gt h) (le_csSup ⟨R,upper⟩ hs)
  refine ⟨r,pos,lt_of_le_of_ne rR (fun eq => fail (eq ▸ ⟨L⟩)),L,high,?_⟩
  rintro ⟨g,cg,right,agree⟩
  have center := (agree (mem_ball_self pos)).trans L.center
  obtain ⟨s,lt,K,_⟩ := PointedProjectionDisk.enlarge_closed hf pos.le g cg right center
  exact high s lt ⟨K⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.maximal_pointed_projection_disk
