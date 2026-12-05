import TwoAxisHelicoid.PaperTheActualFixedFrameOrderedOriginalSpiralCanBeChosenArbitrarilyThinOnAnyPrescribedInitialRadialWindowAndKeepsThatSameMaterialOnEveryAdmissibleFartherContinuation
import TwoAxisHelicoid.PaperAcrossTheWholeMiddleOfAnyTrackedOrderedMinimalLogarithmicRectangleItsPhysicalOneTurnCartesianSlopeJumpDecaysAtTheThreeQuartersPowerFromTheTrueInnerSeparation
import TwoAxisHelicoid.PaperTheTruePhysicalHeightOfTheFixedFrameOriginalMaterialRectangleHasOneCanonicalPositiveAngleLogarithmicParameterOnItsWholeClosedWindow

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- A complete positive angular turn changes the closed material parameter by
exactly one, with the actual physical radius fixed. -/
theorem originalFixedFrameLogHeight_preserves_the_exact_strict_adjacent_material_turn_order_of_the_entire_underlying_original_rectangle
    (s:PaperSurface){R B:ℝ}(rp:0<R)(F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))(a:ℝ)(m:E3):
    let k:=2*Real.pi
    let b:=k • I
    let A:=k*B-k
    let U:=originalPolarLogBox (Real.log R) A
    let h:=originalFixedFrameLogHeight s F a m
    let H:=fun (r:Icc (1:ℝ) R)(y:Icc (0:ℝ) B)=>inner ℝ (a • coordinateToEuclidean (s.position (F (r,y)))) m
    ((∀r y z,z.val=y.val+1→H r y<H r z) ∨ (∀r y z,z.val=y.val+1→H r z<H r y)) →
    ((∀w∈U,h w<h (w+b)) ∨ (∀w∈U,h (w+b)<h w)):=by
  intro k b A U h H order
  have kp:0<k:=by dsimp [k];positivity
  have br:b.re=0:=by simp [b]
  have bi:b.im=k:=by simp [b]
  have next(w:ℂ): (w+b).im/k=w.im/k+1:=by rw [add_im,bi,add_div,div_self kp.ne']
  have raw(w:ℂ)(ww:w∈U):originalFixedFrameClosedLogParameters R B w ∧ originalFixedFrameClosedLogParameters R B (w+b):=by
    obtain ⟨⟨lo,hi⟩,⟨bot,top⟩⟩:=ww
    change w.im<k*B-k at top
    have size:Real.exp w.re∈Icc 1 R:=⟨(Real.one_lt_exp_iff.mpr lo).le,((Real.lt_log_iff_exp_lt rp).mp hi).le⟩
    have ang:w.im/k∈Icc 0 B:=⟨div_nonneg bot.le kp.le,(div_le_iff₀ kp).2 (by linarith only [top,kp,mul_comm B k])⟩
    refine ⟨⟨size,ang⟩,?_,?_⟩
    · simpa only [add_re,br,add_zero] using size
    · change (w+b).im/k∈Icc 0 B
      rw [add_im,bi]
      exact ⟨div_nonneg (add_nonneg bot.le kp.le) kp.le,(div_le_iff₀ kp).2 (by linarith only [top,mul_comm B k])⟩
  have same(w:ℂ)(ww:w∈U):
      ∃r:Icc (1:ℝ) R,∃y z:Icc (0:ℝ) B,z.val=y.val+1 ∧ h w=H r y ∧ h (w+b)=H r z:=by
    obtain ⟨one,two⟩:=raw w ww
    let r:Icc (1:ℝ) R:=⟨Real.exp w.re,one.1⟩
    let y:Icc (0:ℝ) B:=⟨w.im/k,one.2⟩
    let z:Icc (0:ℝ) B:=⟨(w+b).im/k,two.2⟩
    refine ⟨r,y,z,next w,originalFixedFrameLogHeight_at_closed_parameter s F a m one,?_⟩
    rw [show h (w+b)=_ from originalFixedFrameLogHeight_at_closed_parameter s F a m two]
    have eq:(⟨Real.exp (w+b).re,two.1⟩:Icc (1:ℝ) R)=r:=Subtype.ext (by simp [r,br])
    change H ⟨Real.exp (w+b).re,two.1⟩ z=H r z
    rw [eq]
  rcases order with rise|fall
  · left;intro w ww;obtain ⟨r,y,z,eq,older,newer⟩:=same w ww;rw [older,newer];exact rise r y z eq
  · right;intro w ww;obtain ⟨r,y,z,eq,older,newer⟩:=same w ww;rw [older,newer];exact fall r y z eq

/-- The true inner circle gap is at most twice the prescribed thickness,
even after an arbitrarily long outward continuation of the same sheet. -/
theorem a_true_original_rectangle_thin_on_its_initial_material_annulus_has_canonical_logarithmic_height_gap_bounded_by_twice_that_thickness_at_every_closed_turn_in_the_window
    (s:PaperSurface){R B:ℝ}(F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))(a:ℝ)(m:E3)
    {S ζ:ℝ}(thin:∀(r:Icc (1:ℝ) R)(y:Icc (0:ℝ) B),r.val≤S→|inner ℝ (a • coordinateToEuclidean (s.position (F (r,y)))) m|<ζ)
    {w b:ℂ}(br:b.re=0)(one:originalFixedFrameClosedLogParameters R B w)(two:originalFixedFrameClosedLogParameters R B (w+b))(low:Real.exp w.re≤S):
    |originalFixedFrameLogHeight s F a m (w+b)-originalFixedFrameLogHeight s F a m w|<2*ζ:=by
  have left:=thin ⟨Real.exp w.re,one.1⟩ ⟨w.im/(2*Real.pi),one.2⟩ low
  have right:=thin ⟨Real.exp (w+b).re,two.1⟩ ⟨(w+b).im/(2*Real.pi),two.2⟩ (by simpa only [add_re,br,add_zero] using low)
  rw [originalFixedFrameLogHeight_at_closed_parameter s F a m one,originalFixedFrameLogHeight_at_closed_parameter s F a m two]
  exact (abs_sub _ _).trans_lt (by linarith only [left,right])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalFixedFrameLogHeight_preserves_the_exact_strict_adjacent_material_turn_order_of_the_entire_underlying_original_rectangle
#print axioms TwoAxisHelicoid.Paper.a_true_original_rectangle_thin_on_its_initial_material_annulus_has_canonical_logarithmic_height_gap_bounded_by_twice_that_thickness_at_every_closed_turn_in_the_window
