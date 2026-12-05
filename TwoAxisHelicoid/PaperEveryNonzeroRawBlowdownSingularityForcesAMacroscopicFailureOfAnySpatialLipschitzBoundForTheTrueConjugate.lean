import TwoAxisHelicoid.PaperTheTwoGenuineOppositeMacroscopicSheetsCarrySpatiallyCloseMaterialPointsWhoseTrueConjugatesSeparateByTheRadialLength
import TwoAxisHelicoid.PaperEveryMarkedOriginalCompanionSampleAtANonzeroTrueSingularityAnchorsBothOppositeMacroscopicSheetsWithTheSameScaledConjugateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The same genuine end companion of every original surface violates
every uniform spatial Lipschitz bound near each nonzero raw singularity.
The defect is positive on the blowdown scale, throughout a tail of the
actual sequence. No planar leaf, extrinsic slab or symmetry is assumed. -/
theorem every_true_nonzero_singularity_of_an_arbitrary_original_blowdown_has_macroscopic_excess_of_conjugate_distance_over_any_spatial_lipschitz_bound
    (s:PaperSurface) :
    ∃(K:Set s.carrier)(Q:s.carrier→Fin 3→ℝ)(ν:E3→E3),IsCompact K ∧ IsGeometricUnitNormalField s.image ν ∧
      (∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
          fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Q ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∀{a:ℕ→ℝ},(∀i,0<a i)→Tendsto a atTop (𝓝 0)→∀z:E3,z≠0→
      (∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
          H<surfaceCurvatureScale (fun w=>a i • s.position w) p) →
      let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
      let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Q p)
      ∀B≥0,∀ρ>0,∃τ>0,∀ᶠ i in atTop,∃u v:s.carrier,X i u∈ball z ρ ∧ X i v∈ball z ρ ∧
        B*dist (X i u) (X i v)+τ <dist (Y i u) (Y i v):=by
  obtain ⟨K,Q,ν,kc,normal,law,geometry⟩:=the_same_original_end_companion_and_normal_anchor_both_genuine_oppositely_oriented_sheets_at_every_nonzero_blowdown_singularity s
  refine ⟨K,Q,ν,kc,normal,law,?_⟩
  intro a ap shr z nz sing X Y B bp ρ ρp
  have zp:=norm_pos_iff.mpr nz
  let T:=100*Real.pi*(B+1)
  have tp:0<T:=by dsimp [T];positivity
  let η:=min (1/2:ℝ) (1/T)
  have ep:0<η:=lt_min (by norm_num) (by positivity)
  let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
  obtain ⟨σ,L,C,sp,small,Lp,cp,findPair⟩:=geometry ap shr z nz sing (n:=24) (by decide) η ep
  have half:σ≤1/2:=small.trans (min_le_left _ _)
  have speed:σ*T≤1:=(le_div_iff₀ tp).mp (small.trans (min_le_right _ _))
  have sigma:0≤σ*Real.pi:=mul_nonneg sp.le Real.pi_pos.le
  have bσ:0≤σ*Real.pi*B:=mul_nonneg sigma bp
  have slow:(4*Real.pi*σ)*B≤1/25:=by dsimp only [T] at speed;nlinarith only [speed,sigma]
  have coeff:σ*(2*Real.pi*24)≤1:=by dsimp only [T] at speed;nlinarith only [speed,bσ,sigma]
  let r:=min (L/8) (min (ρ/100) (‖z‖/100))
  have rp:0<r:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have r1:r≤L/8:=min_le_left _ _
  have r2:r≤ρ/100:=(min_le_right _ _).trans (min_le_left _ _)
  have r3:r≤‖z‖/100:=(min_le_right _ _).trans (min_le_right _ _)
  have far:(0:E3)∉closedBall z (10*r):=by
    intro hz
    have d:=mem_closedBall.mp hz
    rw [dist_zero_left] at d
    linarith only [d,r3,zp]
  have clean:=raw_compact_region_away_origin_avoids_original_core shr (isCompact_closedBall z (10*r)) far kc
  obtain ⟨h,hp,choose⟩:=findPair r rp (C/r)
  obtain ready:=sing (ball z (min h r)) (ball_mem_nhds z (lt_min hp rp)) 0
  refine ⟨r/10,by positivity,?_⟩
  filter_upwards [choose,ready,clean] with i pick sample outside
  obtain ⟨p,here,_⟩:=sample
  obtain ⟨q,pq,big,pos,_,P,_,_⟩:=pick p (ball_subset_ball (min_le_left _ _) here)
  let ℓ:=C/(κ i q)
  have lp:0<ℓ:=div_pos (zero_lt_one.trans_le cp) pos
  have fit:ℓ≤r:=by
    apply (div_le_iff₀ pos).mpr
    exact (by linarith only [(div_lt_iff₀ rp).mp big] : C≤r*κ i q)
  have near:dist (X i q) z<2*r:=by
    have c:dist (X i q) (X i p)≤r:=by simpa only [dist_comm] using pq.dist_le
    have nearp:dist (X i p) z<r:=(mem_ball.mp here).trans_le (min_le_right _ _)
    linarith only [dist_triangle (X i q) (X i p) z,c,nearp]
  let φ:=P.first.α+Real.pi
  have angled:φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((24-1:ℕ):ℝ)-Real.pi/2):=by
    norm_num [φ]
    constructor <;> linarith only [Real.pi_pos]
  let W:=2*r+3*ℓ+σ*(2*Real.pi*(24:ℕ)*ℓ+2*r)
  have radius:W≤7*r:=by
    have ang:=mul_le_mul_of_nonneg_right coeff lp.le
    have endp:=mul_le_mul_of_nonneg_right half rp.le
    dsimp only [W]
    norm_num only [Nat.cast_ofNat] at *
    nlinarith only [ang,endp,fit]
  have captured(u:s.carrier)(hu:dist (X i u) (X i q)≤W):dist (X i u) z<10*r:=by
    linarith only [dist_triangle (X i u) (X i q) z,hu,near,radius,rp]
  obtain ⟨u,v,uc,vc,close,separate⟩:=genuine_interleaved_original_sheets_produce_spatially_close_points_with_uniformly_separated_true_end_conjugates s normal (fun p t kt dx=>⟨(law p t kt dx).1,fun v=>((law p t kt dx).2 v).1⟩)
    (ap i) lp fit (by linarith only [rp]:r<2*r) (by linarith only [r1,Lp]) (by decide) sp.le half P φ angled
    (fun v hv=>outside v (mem_closedBall.mpr (captured v hv).le))
  have loc(u:s.carrier)(hu:dist (X i u) (X i q)≤W):X i u∈ball z ρ:=mem_ball.mpr ((captured u hu).trans_le (by linarith only [r2,ρp]))
  refine ⟨u,v,loc u uc,loc v vc,?_⟩
  have est:=mul_le_mul_of_nonneg_left close bp
  have ratio:=mul_le_mul_of_nonneg_right slow rp.le
  change (2*r-r)/4≤dist (Y i u) (Y i v) at separate
  change B*dist (X i u) (X i v)≤B*(2*Real.pi*(σ*(2*r))) at est
  nlinarith only [est,ratio,separate,rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_nonzero_singularity_of_an_arbitrary_original_blowdown_has_macroscopic_excess_of_conjugate_distance_over_any_spatial_lipschitz_bound

