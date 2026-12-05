import TwoAxisHelicoid.PaperOnEveryCentralRayOfOneCapturedOppositeMacroscopicSpiralPairTheActualOuterConjugateGapAndEveryMaterialReturnLengthGrowLinearlyFromTheSameCurvatureCore
import TwoAxisHelicoid.PaperTheTruePhysicalEndCompanionHasTheSameAmbientGeometricUnitNormalOnTheEntireOriginalSurface
import TwoAxisHelicoid.PaperEveryOriginalSampleNearANonzeroSingularityHasOneMacroscopicOppositePairCapturingEveryPointAtEightInnerRadii
import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal

/-- On one material pair and its selected macroscopic annulus, the spatial separation is at most the actual slope times the circumference. The distance in the true end conjugate and the length of every physical return exceed one third of the specified radius. -/
def ActualOppositeSpiralOuterPair {S:Type*}[TopologicalSpace S](X Y:S→E3)(q u:S)(r σ h j:ℝ)(d m:E3):Prop:=
  ∃w:S,X u=X q+r • d+h • m ∧ X w=X q+r • d+j • m ∧
    dist (X u) (X w)≤2*Real.pi*(σ*r) ∧ r/3≤dist (Y u) (Y w) ∧
    ∀ρ:ℝ,HasShortPhysicalPath X u w ρ → r/3≤ρ

/-- A single actual end companion works at every nonzero blowdown singularity of the original surface. For all central rays, each outer radius from a fixed multiple of the selected curvature length up to a fixed macroscopic size has the stated two-sheet distortion. -/
theorem every_near_singular_material_sample_has_one_macroscopic_opposite_spiral_pair_with_large_length_to_chord_distortion_at_each_prescribed_radius (s:PaperSurface):
    ∃(Q:s.carrier→Fin 3→ℝ)(ν:E3→E3),IsGeometricUnitNormalField s.image ν ∧
    ∀(a:ℕ→ℝ), (∀i,0<a i) → Tendsto a atTop (𝓝 0) → ∀x:E3,x≠0 →
    (∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun w=>a i • s.position w) p) →
    ∀{n:ℕ},24≤n → ∀η>0,
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Q p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ L C U R:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧ 0<U ∧ 0<R ∧
      ∀d>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball x h →
      ∃v:s.carrier,∃P:OppositelyOrientedOriginalInterleavingSheets s ν (a i) v (C/κ i v) L n σ,
        HasShortPhysicalPath (X i) p v d ∧ H<κ i v ∧ 0<κ i v ∧ (100*(C+U))/κ i v≤R ∧
        ∀φ:ℝ,P.first.α+Real.pi≤φ → φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi →
        ∀r∈Icc ((100*(C+U))/κ i v) R,
          let A:=coordinateToEuclidean ∘ P.first.T.symm
          let z:ℂ:=(Real.log r:ℂ)+(φ:ℂ)*I
          ActualOppositeSpiralOuterPair (X i) (Y i) v (P.first.Ψ z) r σ (P.first.u z)
            (P.secondHeight (r,φ)) (A ![Real.cos φ,Real.sin φ,0]) (A ![0,0,1]):=by
  obtain ⟨K,Q,ν,kc,normal,law⟩:=an_arbitrary_original_surface_has_an_actual_end_conjugate_with_a_single_ambient_geometric_normal_for_all_material_parameters s
  refine ⟨Q,ν,normal,?_⟩
  intro a ap shr x nz blowup n turns η ep X Y κ
  obtain ⟨σ,L,C,U,sp,sη,sm,ang,lp,cp,up,event⟩:=every_original_sample_at_a_nonzero_true_singularity_has_an_opposite_pair_with_uniform_capture_of_all_eight_inner_radii s ap shr x nz blowup turns ep
  let R:=min (L/8) (‖x‖/100)
  have xp:=norm_pos_iff.mpr nz
  have rp:0<R:=lt_min (by positivity) (by positivity)
  have rL:R≤L/8:=min_le_left _ _
  have rx:R≤‖x‖/100:=min_le_right _ _
  refine ⟨σ,L,C,U,R,sp,sη,lp,cp,up,rp,?_⟩
  intro d dp H
  let t:=min d (‖x‖/20)
  have tp:0<t:=lt_min dp (by positivity)
  have td:t≤d:=min_le_left _ _
  have tx:t≤‖x‖/20:=min_le_right _ _
  obtain ⟨h,hp,ev⟩:=event ν normal t tp (max H (100*(C+U)/R))
  have away:(0:E3)∉closedBall x (‖x‖/2):=by
    intro h
    have v:=mem_closedBall.mp h
    rw [dist_zero_left] at v
    linarith only [v,xp]
  refine ⟨min h t,lt_min hp tp,?_⟩
  filter_upwards [ev,raw_compact_region_away_origin_avoids_original_core shr (isCompact_closedBall x (‖x‖/2)) away kc] with i choose miss
  intro p near
  have pn:=mem_ball.mp near
  obtain ⟨v,pv,high,kp,⟨P⟩,capture⟩:=choose p (mem_ball.mpr (pn.trans_le (min_le_left _ _)))
  have txv:dist (X i v) x≤‖x‖/10:=by
    have edge:dist (X i v) (X i p)≤t:=pv.dist_le
    linarith only [edge,dist_triangle (X i v) (X i p) x,pn.trans_le (min_le_right _ _),tx]
  let ℓ:=C/κ i v
  let b:=U/κ i v
  have lpos:0<ℓ:=div_pos (zero_lt_one.trans_le cp) kp
  have bp:0<b:=div_pos up kp
  have small:(100*(C+U))/κ i v≤R:=by
    apply (div_le_iff₀ kp).mpr
    have g:100*(C+U)/R<κ i v:=(le_max_right _ _).trans_lt high
    linarith only [(div_lt_iff₀ rp).mp g]
  have eq:(100*(C+U))/κ i v=100*(ℓ+b):=by dsimp only [ℓ,b];ring
  have bound:100*(ℓ+b)≤R:=eq ▸ small
  refine ⟨v,P,pv.mono td,(le_max_left _ _).trans_lt high,kp,small,?_⟩
  intro φ low upper r range
  have rinner:100*(ℓ+b)≤r:=eq ▸ range.1
  have rcap:=range.2
  have span:2*ℓ<r:=by linarith only [rinner,bp,lpos]
  have radius:r≤L/3:=by linarith only [rcap,rL,lp]
  have room:6*ℓ≤L:=by linarith only [bound,bp,rL,lp]
  let W:=r+3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r)
  have sz:W≤2*r+4*ℓ:=by
    dsimp only [W]
    have s1:σ≤1:=by linarith only [sm]
    have pos:0≤r:=by linarith only [span,lpos]
    nlinarith only [mul_le_mul_of_nonneg_right ang lpos.le,mul_le_mul_of_nonneg_right s1 pos,lpos]
  have out(w:s.carrier)(near:dist (X i w) (X i v)≤2*W+4*b):w∉K:=by
    apply miss w
    apply mem_closedBall.mpr
    change dist (X i w) x≤‖x‖/2
    linarith only [dist_triangle (X i w) (X i v) x,near,sz,txv,rcap,bound,rx,bp,lpos]
  obtain ⟨w,first,second,distance,gap,ret⟩:=every_prescribed_outer_radius_of_one_captured_opposite_spiral_pair_has_a_linear_companion_gap_and_forces_every_outer_material_return_to_be_long
    s normal law (ap i) lpos room span radius turns sp sm ang P ⟨low,upper⟩ bp.le capture out
  have tilt:=the_primary_and_interleaving_actual_heights_are_close_and_uniformly_near_the_true_curvature_center lpos (by linarith only [room,lpos]) (by omega) sp.le P
    (r:=r) (φ:=φ) ⟨by linarith only [span,lpos],by linarith only [radius,lp]⟩ (by linarith only [span,lpos]) ⟨by linarith only [low,Real.pi_pos],by linarith only [upper,Real.pi_pos]⟩
  have cost:r/3≤(r-2*ℓ)/2-4*b:=by linarith only [rinner,lpos,bp]
  exact ⟨w,first,second,distance.le.trans tilt.1,cost.trans gap,fun ρ p=>cost.trans (ret ρ p)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_near_singular_material_sample_has_one_macroscopic_opposite_spiral_pair_with_large_length_to_chord_distortion_at_each_prescribed_radius
