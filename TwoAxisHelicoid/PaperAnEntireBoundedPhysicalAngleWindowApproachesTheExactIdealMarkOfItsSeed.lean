import TwoAxisHelicoid.PaperEveryBoundedMaterialAngleWindowOfTheOriginalSurfaceHasVanishingTrueIdealDiameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Vanishing physical angular diameter in the actual end parameter transfers
a genuine straight ray's ideal endpoint to the entire unbounded angular sheet.
This gives simultaneous convergence, not just convergence for each angle. -/
theorem an_original_log_window_of_vanishing_diameter_converges_uniformly_to_its_true_seed_mark
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){N:s.carrier→E3}{m u:E3}{P:E3→L[ℝ]ℂ}{A:ℝ}(ap:0≤A)
    (W:TrueCenteredAxialLogarithmicWindow s N m u P A)
    (line:ℝ→M)(phys:∀r:ℝ,(line r:E3)=r • u){ω:ℂ}(limit:Tendsto (d ∘ line) atTop (𝓝 ω))
    (diam:∀ε>0,∃L:ℝ,∀z w:{z:ℂ|W.threshold≤z.re ∧ |z.im|≤A},
      L≤(z:ℂ).re→(w:ℂ).re=(z:ℂ).re→dist (d (j (W.graph z))) (d (j (W.graph w)))<ε):
    ∀ε>0,∃L:ℝ,∀z:{z:ℂ|W.threshold≤z.re ∧ |z.im|≤A},L≤(z:ℂ).re→dist (d (j (W.graph z))) ω<ε:=by
  intro ε ep
  obtain ⟨L,close⟩:=diam (ε/2) (half_pos ep)
  have limexp:Tendsto (fun x:ℝ=>d (line (Real.exp x))) atTop (𝓝 ω):=limit.comp Real.tendsto_exp_atTop
  obtain ⟨Q,far⟩:=eventually_atTop.mp ((Metric.tendsto_nhds.mp limexp) (ε/2) (half_pos ep))
  refine ⟨max L Q,?_⟩
  intro z large
  let w:{w:ℂ|W.threshold≤w.re ∧ |w.im|≤A}:=⟨((z:ℂ).re:ℂ),z.2.1,by simpa only [Complex.ofReal_im,abs_zero] using ap⟩
  have mark:j (W.graph w)=line (Real.exp (z:ℂ).re):=by
    apply Subtype.ext
    rw [jp,phys,W.seed w (show (w:ℂ).im=0 from rfl)]
    rfl
  have a:=close z w ((le_max_left _ _).trans large) rfl
  rw [mark] at a
  have b:=far (z:ℂ).re ((le_max_right _ _).trans large)
  exact (dist_triangle _ _ _).trans_lt (by linarith only [a,b])

/-- Any other genuine ideal point has an entire neighborhood disjoint
from all sufficiently far material points of any prescribed bounded-angle
window whose seed converges to the first mark. -/
theorem a_different_ideal_mark_has_a_neighborhood_missing_the_whole_tail_of_a_true_window
    {T:Type*}(x:T→ℝ)(F:T→ℂ){ω ν:ℂ}(diff:ν≠ω)
    (limit:∀ε>0,∃L:ℝ,∀z:T,L≤x z→dist (F z) ω<ε):
    ∃η>0,∃L:ℝ,∀z:T,L≤x z→η≤dist (F z) ν:=by
  let η:=dist ν ω/3
  have pos:0<η:=div_pos (dist_pos.mpr diff) (by norm_num)
  obtain ⟨L,region⟩:=limit η pos
  refine ⟨η,pos,L,?_⟩
  intro z zl
  have d:=dist_triangle ν (F z) ω
  rw [dist_comm ν (F z)] at d
  have a:=region z zl
  dsimp only [η] at a ⊢
  linarith only [d,a,dist_nonneg (x:=ν) (y:=ω)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_original_log_window_of_vanishing_diameter_converges_uniformly_to_its_true_seed_mark
#print axioms TwoAxisHelicoid.Paper.a_different_ideal_mark_has_a_neighborhood_missing_the_whole_tail_of_a_true_window
