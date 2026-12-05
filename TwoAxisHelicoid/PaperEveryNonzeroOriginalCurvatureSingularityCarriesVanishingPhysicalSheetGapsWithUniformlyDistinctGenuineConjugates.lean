import TwoAxisHelicoid.PaperTheActualInterleavingMacroscopicMaterialSheetCollapsesOntoThePrimarySheetAtTheSquareRootRate
import TwoAxisHelicoid.PaperTheActualEndConjugateDistinguishesTwoTrueMaterialPointsOverASpecifiedEndpointOfEveryMacroscopicTurnInterval
import TwoAxisHelicoid.PaperEveryMarkedOriginalCompanionSampleAtANonzeroTrueSingularityAnchorsBothOppositeMacroscopicSheetsWithTheSameScaledConjugateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The separation of the true conjugates stays positive on a fixed
macroscopic scale while the separation of the same physical material
points tends to zero in each chosen neighborhood of the singularity. -/
theorem every_nonzero_original_blowdown_singularity_has_nearby_spatially_coalescing_material_sheets_with_a_uniformly_positive_gap_in_the_true_conjugates_of_any_compatible_true_end_companion
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}(kc:IsCompact K)(normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
          fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Q ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) :
      ∀{a:ℕ→ℝ},(∀i,0<a i)→Tendsto a atTop (𝓝 0)→∀z:E3,z≠0→
      (∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
          H<surfaceCurvatureScale (fun w=>a i • s.position w) p) →
      let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
      let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Q p)
      ∀ρ>0,∃τ>0,∀δ>0,∀ᶠ i in atTop,∃u v:s.carrier,X i u∈ball z ρ ∧ X i v∈ball z ρ ∧
        dist (X i u) (X i v)<δ ∧ τ≤dist (Y i u) (Y i v):=by
  intro a ap shr z nz sing X Y ρ ρp
  have zp:=norm_pos_iff.mpr nz
  obtain ⟨n,M,turns,large,gap⟩:=universal_square_root_turn_gap_for_the_actual_interleaved_original_sheet
  have mp:0<M:=by linarith
  let N:=n+4
  have bigN:24≤N:=by dsimp [N];omega
  let T:=2*Real.pi*(N:ℝ)+1
  have tp:0<T:=by dsimp [T];positivity
  let η:=min (1/2:ℝ) (1/T)
  have ep:0<η:=lt_min (by norm_num) (by positivity)
  let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
  obtain ⟨σ,L,C,sp,small,Lp,cp,_,geometry⟩:=at_every_nonzero_raw_singularity_all_nearby_samples_reach_two_oppositely_oriented_macroscopic_original_sheets s ap shr z nz sing bigN η ep
  have findPair:=geometry ν normal
  have half:σ≤1/2:=small.trans (min_le_left _ _)
  have speed:σ*T≤1:=(le_div_iff₀ tp).mp (small.trans (min_le_right _ _))
  have coeff:σ*(2*Real.pi*(N:ℝ))≤1:=by dsimp only [T] at speed;nlinarith only [speed,sp]
  let r:=min (L/(100*M)) (min (ρ/100) (‖z‖/100))
  have rp:0<r:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have r1:r≤L/(100*M):=min_le_left _ _
  have room:M*(2*r)≤L/2:=by nlinarith only [(le_div_iff₀ (by positivity:0<100*M)).mp r1,Lp]
  have wide:2*r<(7/12:ℝ)*L:=by nlinarith only [room,mul_le_mul_of_nonneg_right large rp.le,rp,Lp]
  have r2:r≤ρ/100:=(min_le_right _ _).trans (min_le_left _ _)
  have r3:r≤‖z‖/100:=(min_le_right _ _).trans (min_le_right _ _)
  have far:(0:E3)∉closedBall z (10*r):=by
    intro hz
    have d:=mem_closedBall.mp hz
    rw [dist_zero_left] at d
    linarith only [d,r3,zp]
  have clean:=raw_compact_region_away_origin_avoids_original_core shr (isCompact_closedBall z (10*r)) far kc
  refine ⟨r/4,by positivity,?_⟩
  intro δ δp
  let J:=8*Real.pi*σ*Real.sqrt (2*r)
  have jp:0<J:=by dsimp [J];positivity
  let κ₀:=min r ((δ/(J+1))^2)/M
  have kpos:0<κ₀:=div_pos (lt_min rp (by positivity)) mp
  obtain ⟨h,hp,choose⟩:=findPair r rp (C/κ₀)
  obtain ready:=sing (ball z (min h r)) (ball_mem_nhds z (lt_min hp rp)) 0
  filter_upwards [choose,ready,clean] with i pick sample outside
  obtain ⟨p,here,_⟩:=sample
  obtain ⟨q,pq,big,pos,P,_,_⟩:=pick p (ball_subset_ball (min_le_left _ _) here)
  let ℓ:=C/(κ i q)
  have lp:0<ℓ:=div_pos (zero_lt_one.trans_le cp) pos
  have tiny:ℓ<κ₀:=by
    apply (div_lt_iff₀ pos).mpr
    exact (by linarith only [(div_lt_iff₀ kpos).mp big] : C<κ₀*κ i q)
  have length:M*ℓ < min r ((δ/(J+1))^2):=by
    have := (lt_div_iff₀ mp).mp tiny
    linarith only [this]
  have len:=length.trans_le (min_le_left _ _)
  have fit:ℓ≤r:=by nlinarith only [len,mul_le_mul_of_nonneg_right large lp.le,lp]
  have smallGap:J*Real.sqrt (M*ℓ)<δ:=by
    have si:Real.sqrt (M*ℓ)<δ/(J+1):=(Real.sqrt_lt' (by positivity)).mpr (length.trans_le (min_le_right _ _))
    have e:=(lt_div_iff₀ (by positivity:0<J+1)).mp si
    nlinarith only [e,Real.sqrt_nonneg (M*ℓ)]
  have near:dist (X i q) z<2*r:=by
    have c:dist (X i q) (X i p)≤r:=by simpa only [dist_comm] using pq.dist_le
    have nearp:dist (X i p) z<r:=(mem_ball.mp here).trans_le (min_le_right _ _)
    linarith only [dist_triangle (X i q) (X i p) z,c,nearp]
  let φ:=P.first.α+2*Real.pi+2*Real.pi*((n/2:ℕ):ℝ)
  obtain ⟨angled,shrink⟩:=gap lp Lp sp half P
  let W:=2*r+3*ℓ+σ*(2*Real.pi*(N:ℝ)*ℓ+2*r)
  have radius:W≤7*r:=by
    have ang:=mul_le_mul_of_nonneg_right coeff lp.le
    have endp:=mul_le_mul_of_nonneg_right half rp.le
    dsimp only [W]
    nlinarith only [ang,endp,fit]
  have captured(u:s.carrier)(hu:dist (X i u) (X i q)≤W):dist (X i u) z<10*r:=by
    linarith only [dist_triangle (X i u) (X i q) z,hu,near,radius,rp]
  obtain ⟨t,edge,u,v,uc,vc,close,separate⟩:=an_actual_companion_gap_is_realized_at_one_of_two_prescribed_material_radii_with_exact_spatial_sheet_separation s normal (fun p t kt dx=>⟨(law p t kt dx).1,fun v=>((law p t kt dx).2 v).1⟩)
    (ap i) lp fit (by linarith only [rp]:r<2*r) wide bigN sp.le half P φ angled
    (fun v hv=>outside v (mem_closedBall.mpr (captured v hv).le))
  have loc(u:s.carrier)(hu:dist (X i u) (X i q)≤W):X i u∈ball z ρ:=mem_ball.mpr ((captured u hu).trans_le (by linarith only [r2,ρp]))
  have tr:t∈Icc r (2*r):=by
    rcases Set.mem_insert_iff.mp edge with eq|eq
    · rw [eq];exact left_mem_Icc.mpr (show r≤2*r by linarith only [rp])
    · rw [Set.mem_singleton_iff.mp eq];exact right_mem_Icc.mpr (show r≤2*r by linarith only [rp])
  refine ⟨u,v,loc u uc,loc v vc,?_,?_⟩
  · rw [close]
    have bd:= shrink t (len.le.trans tr.1) ((mul_le_mul_of_nonneg_left tr.2 mp.le).trans room)
    exact bd.trans_lt ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt tr.2) (by positivity:0≤8*Real.pi*σ))
      (Real.sqrt_nonneg _)).trans_lt smallGap)
  · change (2*r-r)/4≤dist (Y i u) (Y i v) at separate
    linarith only [separate]
theorem every_nonzero_original_blowdown_singularity_has_nearby_spatially_coalescing_material_sheets_with_a_uniformly_positive_gap_in_the_true_conjugates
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
      ∀ρ>0,∃τ>0,∀δ>0,∀ᶠ i in atTop,∃u v:s.carrier,X i u∈ball z ρ ∧ X i v∈ball z ρ ∧
        dist (X i u) (X i v)<δ ∧ τ≤dist (Y i u) (Y i v) :=by
  obtain ⟨K,Q,ν,kc,normal,law⟩:=an_arbitrary_original_surface_has_an_actual_end_conjugate_with_a_single_ambient_geometric_normal_for_all_material_parameters s
  exact ⟨K,Q,ν,kc,normal,law,every_nonzero_original_blowdown_singularity_has_nearby_spatially_coalescing_material_sheets_with_a_uniformly_positive_gap_in_the_true_conjugates_of_any_compatible_true_end_companion s kc normal law⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_original_blowdown_singularity_has_nearby_spatially_coalescing_material_sheets_with_a_uniformly_positive_gap_in_the_true_conjugates

