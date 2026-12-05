import TwoAxisHelicoid.PaperTrueProjectionOfScaledNoncoreDisk
import TwoAxisHelicoid.PaperOriginalRadialMinimumNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- At radius-of-closest-approach scales the genuine noncore component
carries an entire fixed tangent disk, with errors tending to zero. -/
theorem actual_deep_ball_minima_carry_projected_graph_disks
    (s:PaperSurface) (core:s.carrier) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    (R:ℕ→ℝ) (p:ℕ→s.carrier) (grow:Tendsto R atTop atTop)
    (miss:∀i,p i∉connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 (R i)) core):
    let X:=coordinateToEuclidean ∘ s.position
    let d:=fun i=>‖X (p i)‖
    let v:=fun i=>(d i)⁻¹ • X (p i)
    Tendsto d atTop atTop→Tendsto (fun i=>d i/R i) atTop (𝓝 0)→
    (∀i (w:ℂ),inner ℝ (X (p i)) (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ (p i)).symm) ((chartAt ℂ (p i)) (p i)) w))=0)→
    ∀T:ℝ,0<T→∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∃g:E3→s.carrier,g 0=p i ∧ ContinuousOn g (ball 0 T) ∧
      ∀u:E3,‖u‖<T→inner ℝ u (v i)=0→
      g u∈connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i) ∧
      dist ((d i)⁻¹ • X (g u)) (v i+u)<η ∧ ‖N (X (g u))-N (X (p i))‖<η ∧ fixedNormalProjection (v i) ((d i)⁻¹ • X (g u)-v i)=u:=by
  intro X d v high ratio ort T tp η ep
  obtain ⟨ε,C,esp,cp,raw⟩:=original_noncore_graph_sections_at_position_scale
  obtain ⟨B,_,curves⟩:=raw s core normal
  have tend(k:ℝ):Tendsto (fun i=>k*(d i/R i)) atTop (𝓝 0):=by simpa only [mul_zero] using ratio.const_mul k
  have bound(k:ℝ){e:ℝ}(pos:0<e):∀ᶠ i in atTop,k*(d i/R i)<e:=(tend k).eventually (gt_mem_nhds pos)
  filter_upwards [grow.eventually_ge_atTop B, high.eventually_gt_atTop 0,grow.eventually_gt_atTop 0,
    bound (1+4*T) esp,bound (4*C*T) (show 0<(1:ℝ)/4 by norm_num),bound (16*C*T^2) ep,bound (4*C*T) ep] with i big dp rp a b e1 e2
  obtain ⟨g,zero,cont,spec⟩:=curves (R i) big (p i) (miss i) dp T tp a b.le
  obtain ⟨_,nor⟩:=original_radial_critical_point_has_radial_normal s normal (p i) dp (ort i)
  change N (X (p i))=v i ∨ N (X (p i))= -v i at nor
  refine ⟨g,zero,cont,?_⟩
  intro u hu tang
  have orig:inner ℝ u (N (X (p i)))=0:=by
    rcases nor with h|h
    · rwa [h]
    · rw [h,inner_neg_right,tang,neg_zero]
  obtain ⟨same,deviation,turn,proj⟩:=spec u (mem_ball_zero_iff.mpr hu) orig
  have rat:0≤d i/R i:=div_nonneg dp.le rp.le
  refine ⟨same,deviation.trans_lt ?_,turn.trans_lt ?_,?_⟩
  · calc
      _≤16*C*(d i/R i)*T^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.le _) (by positivity)
      _<η:=by nlinarith only [e1]
  · calc
      _≤4*C*(d i/R i)*T:=mul_le_mul_of_nonneg_left hu.le (by positivity)
      _<η:=by nlinarith only [e2]
  · change fixedNormalProjection (N (X (p i))) ((d i)⁻¹ • X (g u)-v i)=u at proj
    rcases nor with h|h
    · rwa [h] at proj
    · simpa only [h,fixedNormalProjection_apply,projectedTangentVelocity_neg] using proj
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_deep_ball_minima_carry_projected_graph_disks
