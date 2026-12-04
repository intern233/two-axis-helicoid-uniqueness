import TwoAxisHelicoid.PaperSpinPlanarQuarticSaddle
import TwoAxisHelicoid.PaperSpinSaddleClosedPieces

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spinPlanarSaddleChart_model_disk : ball (0:ℂ) (1/3) ⊆ spinPlanarSaddleChart.target := by
  intro z hz
  change z.im^2<1/4
  have h:|z.im|<1/3:= (Complex.abs_im_le_norm z).trans_lt (by simpa only [mem_ball,dist_zero_right] using hz)
  nlinarith [sq_abs z.im,abs_nonneg z.im]

theorem spinQuarticMorse_cut_motion {a:ℝ} (ap:0<a) (room:6*a<1/3) :
    ∃ (w:ℂ→ℝ) (_K:SpinSaddleCutData spinPlanarMorseHeight w 0 1 a spinPlanarSaddleChart),
      Nonempty (SpinCriticalBandMotion spinPlanarMorseHeight w 0) := by
  let c:=spinPlanarSaddleChart
  have ok:closedBall (0:ℂ) (4*a)⊆c.target:= (closedBall_subset_ball (by linarith : 4*a<1/3)).trans spinPlanarSaddleChart_model_disk
  obtain ⟨w,sm,localW,out⟩:=spin_extend_coordinate_bump c ok (spinMorseBlockWeight a) (spinMorseBlockWeight_smooth a)
    (fun z hz=>spinMorseBlockWeight_off ap z (by linarith [spinMorseNorm_le_twice_cross z]))
  have off (y:ℂ) (ys:y∉spinSaddleCutSquare c a):w y=0:=by
    by_cases hy:y∈c.source
    · rw [localW _ hy]
      apply spinMorseBlockWeight_off ap
      by_contra! no
      obtain ⟨x1,x2⟩:=max_lt_iff.mp no
      exact ys ⟨hy,by linarith,by linarith⟩
    · exact (out _ hy).self_of_nhds
  let K:SpinSaddleCutData spinPlanarMorseHeight w 0 1 a c:=
    ⟨1/3,spinPlanarSaddleChart_model_disk,ap,room,fun y hy=>by simpa only [one_mul,zero_add] using spinPlanarSaddleChart_height y hy,localW,off⟩
  have unit (y:ℂ):w y∈Icc 0 1:=by
    by_cases hy:y∈c.source
    · rw [localW _ hy];exact spinMorseBlockWeight_bounds _ _
    · rw [(out _ hy).self_of_nhds];exact ⟨le_rfl,zero_le_one⟩
  have cs:(0:ℂ)∈c.source:=by change (0:ℝ)^2<1/2;norm_num
  have cz:c 0=0:=by apply Complex.ext <;> simp [c,spinPlanarSaddleChart,spinSaddleVerticalWrite]
  have near:w=ᶠ[𝓝 (0:ℂ)] 1:=by
    have cc:=spinMorseCrossRadius_continuous.continuousAt.comp (c.toOpenPartialHomeomorph.continuousAt cs)
    have hi:spinMorseCrossRadius (c 0)<a:=by rw [cz];simpa [spinMorseCrossRadius] using ap
    filter_upwards [c.open_source.mem_nhds cs,cc (Iio_mem_nhds hi)] with z hs hz
    exact (localW z hs).trans (spinMorseBlockWeight_one ap _ hz.le)
  exact ⟨w,K,spinCriticalBandMotion_exists spinPlanarMorseHeight_smooth.contMDiff sm unit (by norm_num : 0<(1/8:ℝ)) spinPlanarMorse_band_compact near spinPlanarMorse_band_regular⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuarticMorse_cut_motion
