import TwoAxisHelicoid.PaperDeepComponentProjectionBallControl
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- One bounded-curvature original piece is enough at a nonzero physical
limit point: a genuinely singular ball would place all nearby material
in one subcomponent, including a point of large curvature. -/
theorem deep_marked_component_excludes_original_singular_blowup
    (s:PaperSurface) (core:s.carrier) (R d:ℕ→ℝ) (p:ℕ→s.carrier)
    (dp:∀i,0<d i) (rp:∀i,0<R i) (grow:Tendsto R atTop atTop) (high:Tendsto d atTop atTop)
    (ratio:Tendsto (fun i=>d i/R i) atTop (𝓝 0))
    (miss:∀i,p i∉connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 (R i)) core)
    (x:E3) (xn:x≠0):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>(d i)⁻¹ • X q
    (∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∃q∈connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i),dist (Y i q) x<η)→
    ¬(∀V∈𝓝 x,∀K:ℝ,∀ᶠ i:ℕ in atTop,∃q:s.carrier,Y i q∈V ∧ K<surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q):=by
  intro X Y marks blow
  let r:=‖x‖/2
  have pos:0<r:=div_pos (norm_pos_iff.mpr xn) (by norm_num)
  obtain ⟨k,kp,ks,raw⟩:=raw_singular_samples_in_one_original_disk
  let a:=fun i=>(d i)⁻¹
  have shrink:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  have cut:=raw s (a:=a) (fun i=>inv_pos.mpr (dp i)) shrink x xn blow r pos le_rfl
  let A:=‖x‖+r+1
  have ap:0<A:=by dsimp [A];positivity
  have kr:0<k*r:=mul_pos kp pos
  have kr' : k*r≤r:=(mul_le_mul_of_nonneg_right (show k≤1 by linarith) pos.le).trans_eq (one_mul _)
  have normOf{y:E3}(near:dist y x<r):‖y‖<A:=by
    have tri:=dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at tri
    dsimp only [A];linarith only [tri,near]
  have same:=deep_noncore_component_has_vanishing_scaled_curvature s core R d p dp rp grow ratio miss A ap 1 zero_lt_one
  obtain ⟨i,hi,hk,hm,hb⟩:=(cut.and (same.and ((marks _ kr).and (blow (ball x (k*r)) (ball_mem_nhds _ kr) 1)))).exists
  obtain ⟨t,ts,o,_,_,one⟩:=hi
  let U:=X ⁻¹' ball 0 (R i)
  let L:=(Y i) ⁻¹' ball x t
  have eq:coordinateToEuclidean ∘ (fun w=>(d i)⁻¹ • s.position w)=Y i:=by funext q;exact map_smul _ _ _
  change ∀q:s.carrier,(coordinateToEuclidean ∘ (fun w=>(d i)⁻¹ • s.position w)) q∈ball x (k*r)→
    q∈connectedComponentIn ((coordinateToEuclidean ∘ (fun w=>(d i)⁻¹ • s.position w)) ⁻¹' ball x t) o at one
  rw [eq] at one
  have sub:L⊆U:=by
    intro q hq
    exact hk.1 (mem_ball_zero_iff.mpr (normOf ((mem_ball.mp hq).trans ts.2)))
  obtain ⟨q,hq,qnear⟩:=hm
  obtain ⟨z,znear,zcurv⟩:=hb
  have oq: q∈connectedComponentIn U o:=connectedComponentIn_mono o sub (one q qnear)
  have oz: z∈connectedComponentIn U o:=connectedComponentIn_mono o sub (one z znear)
  have v:z∈connectedComponentIn U (p i):=by
    rw [(connectedComponentIn_eq hq).trans (connectedComponentIn_eq oq).symm];exact oz
  exact zcurv.not_ge (hk.2 z v (normOf ((mem_ball.mp znear).trans_le kr'))).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deep_marked_component_excludes_original_singular_blowup
