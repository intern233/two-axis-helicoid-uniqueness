import TwoAxisHelicoid.PaperRecenteredEndDisks
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Function Set Metric Topology
open scoped ContDiff Manifold Topology

/-- The global embedded-disk sequence attached to any genuine nonzero
singular point. All disks are components of actual dilates of the original
end; their radii and actual curvature at the center tend to infinity. -/
theorem raw_nonzero_singular_point_expanding_embedded_disk_sequence (s : PaperSurface)
    (a : ℕ→ℝ) (ap : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0))
    {x : E3} (nx : x≠0)
    (concentrates : ∀ V∈𝓝 x, ∀ K:ℝ, ∀ᶠ n in atTop, ∃ p:s.carrier,
        a n • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun q=>a n • s.position q) p) :
    ∃ (φ:ℕ→ℕ) (b:ℕ→ℝ) (p:ℕ→s.carrier) (U:ℕ→Set s.carrier) (r:ℕ→ℝ),
      let c := fun n=>b n*a (φ n)
      let Y := fun n q=>c n • (s.position q-s.position (p n))
      StrictMono φ ∧ (∀ n,0<b n) ∧ Tendsto b atTop atTop ∧
        Tendsto c atTop (𝓝 0) ∧
        Tendsto (fun n=>b n * dist (a (φ n) • coordinateToEuclidean (s.position (p n))) x) atTop (𝓝 0) ∧
        (∀ n,p n∈U n ∧ ThinSlabVerticalDisk s.carrier (Y n) (U n) (r n) 2) ∧
        Tendsto r atTop atTop ∧ Tendsto (fun n=>surfaceCurvatureScale (Y n) (p n)) atTop atTop := by
  let k (n:ℕ) := (n:ℝ)+1
  let b n := 10*k n/‖x‖
  have kp (n) : 0<k n := by dsimp [k]; positivity
  have bp (n) : 0<b n := div_pos (mul_pos (by norm_num) (kp n)) (norm_pos_iff.mpr nx)
  have kg : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono (fun (n:ℕ)=>show (n:ℝ)≤k n by dsimp [k]; linarith) tendsto_natCast_atTop_atTop
  have bg : Tendsto b atTop atTop := by
    have d : 0<10/‖x‖ := div_pos (by norm_num) (norm_pos_iff.mpr nx)
    convert Filter.Tendsto.const_mul_atTop d kg using 1
    ext n
    dsimp [b]
    ring
  obtain ⟨φ,mono,w⟩:=extraction_forall_of_eventually fun n=>
    raw_recentered_expanding_end_disks_eventually s a ap shrinks nx concentrates (k n) (kp n)
  choose p U r inside lower _ scaled center disk high using w
  have lim : Tendsto (fun n=>1/k n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨φ,b,p,U,r,mono,bp,bg,?_,?_,fun n=>⟨inside n,disk n⟩,?_,?_⟩
  · exact squeeze_zero (fun n=>(mul_pos (bp n) (ap _)).le) (fun n=>(scaled n).le) lim
  · exact squeeze_zero (fun n=>mul_nonneg (bp n).le dist_nonneg) (fun n=>(center n).le) lim
  · exact tendsto_atTop_mono (fun n=>(lower n).le) kg
  · exact tendsto_atTop_mono (fun n=>(high n).le) kg

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonzero_singular_point_expanding_embedded_disk_sequence
