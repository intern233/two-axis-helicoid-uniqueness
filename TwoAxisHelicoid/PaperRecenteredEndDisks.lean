import TwoAxisHelicoid.PaperRecenteredDiskScale
import TwoAxisHelicoid.ThinSlabPositiveDilation
import TwoAxisHelicoid.PaperRawBlowdownAxisSelection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Function Set Metric Topology
open scoped ContDiff Manifold Topology

/-- Every nonzero center of curvature concentration on a blowdown
produces genuine closed embedded disks from the end. Measured in the new
coordinates, their marked centers approximate the prescribed center with
error below 1/k, the disk radii exceed k, and the curvature exceeds k.
The total dilation from the original surface can itself be chosen below 1/k. -/
theorem raw_recentered_expanding_end_disks_eventually (s : PaperSurface)
    (a : ℕ → ℝ) (ap : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0))
    {x : E3} (nx : x≠0)
    (concentrates : ∀ V∈𝓝 x, ∀ K:ℝ, ∀ᶠ n in atTop, ∃ p:s.carrier,
        a n • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (k : ℝ) (kp : 0<k) :
    let b := 10*k/‖x‖
    ∀ᶠ n in atTop,∃ (p:s.carrier) (V:Set s.carrier) (r:ℝ),
      p∈V ∧ k<r ∧ r<3*k ∧ b*a n<1/k ∧
      b*dist (a n • coordinateToEuclidean (s.position p)) x<1/k ∧
      ThinSlabVerticalDisk s.carrier (fun q=>(b*a n) • (s.position q-s.position p)) V r 2 ∧
      k<surfaceCurvatureScale (fun q=>(b*a n) • (s.position q-s.position p)) p := by
  intro b
  let X := coordinateToEuclidean ∘ s.position
  obtain ⟨B,_,cuts⟩ := paper_centered_end_disks s
  have xp := norm_pos_iff.mpr nx
  have bp : 0<b := div_pos (by positivity) xp
  have bx : b*‖x‖=10*k := div_mul_cancel₀ _ xp.ne'
  have core : Tendsto (fun n=>a n*B) atTop (𝓝 0) := by simpa using shrinks.mul_const B
  have total : Tendsto (fun n=>b*a n) atTop (𝓝 0) := by simpa using shrinks.const_mul b
  let δ := min (‖x‖/4) ((1/k)/b)
  have dp : 0<δ := lt_min (by positivity) (div_pos (one_div_pos.mpr kp) bp)
  filter_upwards [concentrates _ (ball_mem_nhds x dp) (k*b),
    (tendsto_order.mp core).2 (‖x‖/4) (by positivity),
    (tendsto_order.mp total).2 (1/k) (one_div_pos.mpr kp)] with n hn cn tn
  obtain ⟨p,near,curvature⟩ := hn
  change dist (a n • X p) x<δ at near
  have err := near.trans_le (min_le_right _ _)
  have center : b*dist (a n • X p) x<1/k := (lt_div_iff₀' bp).mp err
  have normlower : ‖x‖-‖x‖/4 < a n*‖X p‖ := by
    have nd := norm_sub_norm_le x (a n • X p)
    rw [← dist_eq_norm,dist_comm] at nd
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ap n)] at nd
    linarith only [near.trans_le (min_le_left _ _),nd]
  let d := (‖x‖/10)/a n
  have dn : d*a n=‖x‖/10 := div_mul_cancel₀ _ (ap n).ne'
  have admissible : B+5*d≤‖X p‖ := by
    apply (mul_le_mul_iff_left₀ (ap n)).mp
    rw [add_mul]
    nlinarith only [dn,cn,normlower]
  obtain ⟨R,rb,pv,disk,_⟩ := cuts d (div_pos (by positivity) (ap n)) p admissible
  let c := b*a n
  have cp : 0<c := mul_pos bp (ap n)
  have cd : c*d=k := by
    calc c*d=b*(d*a n) := by dsimp [c]; ring
         _=k := by rw [dn]; linarith only [bx]
  have lo := mul_lt_mul_of_pos_left rb.1 cp
  have hi := mul_lt_mul_of_pos_left rb.2 cp
  refine ⟨p,_,c*(R/2),pv,?_,?_,tn,center,disk.positive_dilation cp,?_⟩
  · nlinarith only [lo,cd,kp]
  · nlinarith only [hi,cd,kp]
  have curv : surfaceCurvatureScale (fun q=>c • (s.position q-s.position p)) p =
      surfaceCurvatureScale s.position p/c :=
    minimal_chart_curvature_scale_positive_dilation (s.regular_charts p)
      ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (s.minimal p) cp _
  rw [curv]
  rw [surface_curvature_under_raw_dilation s (ap n)] at curvature
  apply (lt_div_iff₀ cp).mpr
  simpa only [c,mul_assoc] using (lt_div_iff₀ (ap n)).mp curvature

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_recentered_expanding_end_disks_eventually
