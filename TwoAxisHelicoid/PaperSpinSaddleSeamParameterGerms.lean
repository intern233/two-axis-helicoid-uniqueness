import TwoAxisHelicoid.PaperSpinSaddleSplitHomeomorph

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinSaddleSeamRadius (a:ℝ) (last:Bool) (t:ℝ) := if last then 3*a+(1-t) else 3*a+t

theorem spinSaddleSeamRadius_continuous (a:ℝ) (last:Bool) : Continuous (spinSaddleSeamRadius a last) := by
  cases last
  · exact continuous_const.add continuous_id
  · exact continuous_const.add (continuous_const.sub continuous_id)

theorem spinSaddleSeamRadius_at (a:ℝ) (last:Bool) : spinSaddleSeamRadius a last (spinSaddleCutEndpoint last)=3*a := by
  cases last <;> simp [spinSaddleCutEndpoint,spinSaddleSeamRadius]

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f w:Y→ℝ} {h s a:ℝ}
  {c:PartialDiffeomorph Rp Rp Y ℂ ∞} {I:Type} {sw:Bool}

theorem spinSaddle_arc_parameter_germ (D:SpinSaddleExteriorCoordinates f h a c sw I) (ap:0<a) (n last:Bool) :
    (D.arcs n).path =ᶠ[𝓝 ((spinSaddleCutEndpoint last):ℝ)]
      (fun t=>c.symm (spinMorseArmPoint (spinSaddleCutDirection sw n last) (spinSaddleSeamRadius a last t))) := by
  have near:∀ᶠ t in 𝓝 ((spinSaddleCutEndpoint last):ℝ),2*a<spinSaddleSeamRadius a last t:=
    (spinSaddleSeamRadius_continuous a last).continuousAt (Ioi_mem_nhds (by rw [spinSaddleSeamRadius_at];linarith))
  cases last
  · filter_upwards [(D.arcs n).leftGerm,near] with t eq ht
    change 2*a<3*a+t at ht
    have pos:0<3*a+t:=by linarith
    have gg:=spinSaddleGraph_tails (e:=D.smoothing) ap (show 2*a≤|3*a+t| by rw [abs_of_pos pos];exact ht.le)
    rw [abs_of_pos pos] at gg
    rw [eq]
    apply congrArg c.symm
    cases n <;> apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,spinMorseArmPoint,spinMorseArmSign,spinSaddleCutDirection,spinSaddleSeamRadius,gg]
  · filter_upwards [(D.arcs n).rightGerm,near] with t eq ht
    let r:=3*a+(1-t)
    have rr:-(3*a)+(t-1)= -r:=by dsimp [r];ring
    change 2*a<r at ht
    have pos:0<r:=by linarith
    have gg:=spinSaddleGraph_tails (e:=D.smoothing) ap (show 2*a≤|-r| by rw [abs_neg,abs_of_pos pos];exact ht.le)
    rw [abs_neg,abs_of_pos pos] at gg
    rw [eq]
    simp only [rr]
    change spinSaddlePhysicalArm c a D.smoothing true (if sw then !n else n) (-r)=c.symm (spinMorseArmPoint (spinSaddleCutDirection sw n true) r)
    apply congrArg c.symm
    cases sw <;> cases n <;> apply Complex.ext <;> simp [spinSaddleAxisJet,spinSaddlePositiveJet,spinMorseArmPoint,spinMorseArmSign,spinSaddleCutDirection,gg]

theorem spinSaddle_arc_chart_germ (K:SpinSaddleCutData f w h s a c) (D:SpinSaddleExteriorCoordinates f h a c sw I) (n last:Bool) :
    (fun t=>c ((D.arcs n).path t)) =ᶠ[𝓝 ((spinSaddleCutEndpoint last):ℝ)]
      fun t=>spinMorseArmPoint (spinSaddleCutDirection sw n last) (spinSaddleSeamRadius a last t) := by
  let p:ℝ:=(spinSaddleCutEndpoint last:ℝ)
  let r:=spinSaddleSeamRadius a last
  have rp:r p=3*a:=spinSaddleSeamRadius_at a last
  have H:∀ᶠ t in 𝓝 p,r t∈Ioo 0 (K.R/2):=(spinSaddleSeamRadius_continuous a last).continuousAt
    (Ioo_mem_nhds (by change 0<r p;rw [rp];linarith [K.positive]) (by change r p<K.R/2;rw [rp];linarith [K.room]))
  filter_upwards [H,spinSaddle_arc_parameter_germ D K.positive n last] with t ht eq
  rw [eq]
  apply c.right_inv
  apply K.disk
  rw [mem_ball,dist_zero_right]
  have bd:=spinMorseNorm_le_twice_cross (spinMorseArmPoint (spinSaddleCutDirection sw n last) (r t))
  rw [spinMorseArmRadius _ _ ht.1.le] at bd
  linarith [ht.2]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddle_arc_chart_germ
