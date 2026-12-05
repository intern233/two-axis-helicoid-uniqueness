import TwoAxisHelicoid.PaperTheUniformInterleavingComponentCountAtACapturedOriginalCurvatureCoreBoundsTheNumberOfAllActualMaterialHeightsInEachSpecifiedMacroscopicTurnGapFiberOfThatDisk
import TwoAxisHelicoid.PaperEachIntrinsicallyControlledOriginalBlowupCoreExhibitsItsActualCapturedDiskItsMacroscopicCutRadiusAndOneWholeOrderedInterleavingSpiralGapInOneFrame
import TwoAxisHelicoid.PaperAtAnyGenuineNonzeroSingularityAllOriginalMaterialInOneFixedPhysicalWindowIsCapturedByEveryLargeActualCenteredDiskWhoseCenterLiesInThatSameWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold ENNReal
def OriginalWindowTurnGapFiberBound {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{σ C₁ C₂ C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n σ C₁ C₂ C₃)(z:E3)(δ M:ℝ):Prop:=
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let Z:=fun p=>w.band.frame (a • s.position p-a • s.position q)
    let u:=fun x:ℝ×ℝ=>w.band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let strip:=otherHalfBandStrip ((3/4:ℝ)*ℓ) ((7/24:ℝ)*R/C₂) (w.graph.α+Real.pi/2)
      (w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2)
    ∀x∈strip,∀{m:ℕ}(b:Fin m→ℝ),Injective b →
      (∀j,u (x.1,x.2+2*Real.pi)<b j ∧ b j<u x ∧ ∃p:s.carrier,X p∈ball z δ ∧ Z p=otherHalfBandMap (x.1,x.2,b j)) → (m:ℝ)≤M

theorem every_sample_near_a_genuine_nonzero_singularity_reaches_one_actual_macroscopic_cm_spiral_having_a_uniform_rank_bound_on_all_original_material_in_every_turn_gap_fiber_inside_a_fixed_physical_window
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {n:ℕ}(turns:24≤n){η:ℝ}(ηp:0<η):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ R C D C₃ δ M:ℝ,0<σ ∧ σ≤η ∧ σ≤1/1000 ∧ 2*Real.pi*(n:ℝ)*σ≤1/100 ∧ 0<R ∧ 1≤C ∧ 8≤D ∧ 0<C₃ ∧ 0<δ ∧ 0<M ∧
      ∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧ dist (X i q) z<δ/2 ∧ 8*D*100*(C/κ i q)<R ∧
        ∃w:OriginalCapturedSpiralGapWitness s (a i) q (C/κ i q) R n σ C D C₃,
          (X i) ⁻¹' ball z δ ⊆ connectedComponentIn ((X i) ⁻¹' ball (X i q) w.cut) q ∧
          OriginalWindowTurnGapFiberBound w z δ M:=by
  intro X κ
  obtain ⟨σ₀,s₀,pairs⟩:=every_intrinsically_controlled_high_curvature_core_exhibits_the_actual_large_centered_cut_and_all_cm_data_for_one_genuine_macroscopic_spiral_gap
  let E:=2*Real.pi*(n:ℝ)+1
  have Ep:0<E:=by dsimp [E];positivity
  let σ:=min (min σ₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))
  have sp:0<σ:=lt_min (lt_min s₀ ηp) (lt_min (by norm_num) (div_pos (by norm_num) Ep))
  have smin:σ≤σ₀:=(min_le_left _ _).trans (min_le_left _ _)
  have sη:σ≤η:=(min_le_left _ _).trans (min_le_right _ _)
  have slim:σ≤1/1000:=(min_le_right _ _).trans (min_le_left _ _)
  have total:= (le_div_iff₀ Ep).mp ((min_le_right (min σ₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))).trans (min_le_right _ _))
  have prod:2*Real.pi*(n:ℝ)*σ≤1/100:=by change σ*E≤1/100 at total;dsimp only [E] at total;nlinarith only [total,sp]
  obtain ⟨C,D,C₃,c1,d8,c3,all⟩:=pairs turns sp slim smin prod
  obtain ⟨B,_,gen⟩:=all s
  have cp:0<C:=zero_lt_one.trans_le c1
  obtain ⟨V,F,vp,fp,access⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths (5*C) (by positivity)
  obtain ⟨B',_,get⟩:=access s
  let R:=‖z‖/32
  have rp:0<R:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  let A:=(Real.pi/2)*(Real.cosh (2*(V+1))-1)
  let Q:=Real.pi*(C/2)^2
  have an:0≤A:=mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh _))
  have qp:0<Q:=mul_pos Real.pi_pos (sq_pos_of_pos (by positivity))
  have dp:0<D:=by linarith only [d8]
  obtain ⟨δ,δp,δr,captured⟩:=all_original_material_in_one_fixed_window_of_a_true_singularity_belongs_to_every_sufficiently_large_original_ball_component_centered_in_the_same_window s ap shr nz sing rp
  refine ⟨σ,R,C,D,C₃,δ,A/Q+1,sp,sη,slim,prod,rp,c1,d8,c3,δp,by linarith only [div_nonneg an qp.le],?_⟩
  intro θ ep H
  let G:=max H ((F+8*D*100*C)/R)
  let W:=max (9*C) (V+1)
  have wp:0<W:=lt_of_lt_of_le (by positivity :0<9*C) (le_max_left _ _)
  obtain ⟨h,hp,cores⟩:=every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair s ap shr z nz sing (min θ (δ/4)) (lt_min ep (by positivity)) W wp G
  have lim:∀ᶠ i in atTop,a i*B<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  have lim':∀ᶠ i in atTop,a i*B'<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B') atTop (𝓝 0) by simpa using shr.mul_const B')).2 _ rp
  refine ⟨min h (δ/4),lt_min hp (by positivity),?_⟩
  filter_upwards [cores,lim,lim',captured] with i select limit limit' capture
  intro p pn
  obtain ⟨q,pq,big,pos,ctrl⟩:=select p (ball_subset_ball (min_le_left _ _) pn)
  have mult:F+8*D*100*C<κ i q*R:=(div_lt_iff₀ rp).mp ((le_max_right H _).trans_lt big)
  have extra:0<8*D*100*C:=by positivity
  have f:F/κ i q<R:=(div_lt_iff₀ pos).mpr (by linarith only [mult,extra,mul_comm (κ i q) R])
  have fits:8*D*100*(C/κ i q)<R:=by rw [←mul_div_assoc,div_lt_iff₀ pos];linarith only [mult,fp,mul_comm (κ i q) R]
  have near:dist (X i p) z<δ/4:=(mem_ball.mp pn).trans_le (min_le_right _ _)
  have closer:dist (X i q) z<δ/2:=by linarith only [dist_triangle (X i q) (X i p) z,pq.dist_le,near,min_le_right θ (δ/4)]
  have close:=closer.trans (half_lt_self δp)
  have lower:‖z‖≤dist (X i q) z+‖X i q‖:=by simpa only [dist_zero_right,dist_comm z (X i q)] using dist_triangle z (X i q) 0
  have far:a i*B+5*R≤‖X i q‖:=by dsimp only [R] at *;linarith only [lower,limit,close,δr,norm_nonneg z]
  have far':a i*B'+F/κ i q≤‖X i q‖:=by dsimp only [R] at *;linarith only [lower,limit',f,close,δr,norm_nonneg z]
  have cU(w:s.carrier)(path:HasShortPhysicalPath (X i) q w (9*(C/κ i q))):κ i w≤2*κ i q:=by
    apply ctrl w
    apply path.mono
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_left _ _) pos.le
  have cV(w:s.carrier)(path:HasShortPhysicalPath (X i) q w ((V+1)/κ i q)):κ i w≤2*κ i q:=
    ctrl w (path.mono (div_le_div_of_nonneg_right (le_max_right _ _) pos.le))
  obtain ⟨w⟩:=gen (a i) (ap i) R rp q far pos fits cU
  have short:=get (a i) (ap i) q pos far' cV
  have area:=the_entire_measured_physical_window_of_a_captured_curvature_core_has_universal_normalized_area s (ap i) pos vp q cV (fun v near=>(short v near).1)
  have count:OriginalSpiralGapComponentBound s (a i) q (C/κ i q) n σ (A/Q+1):=by
    intro V₀ t β R' C₁ C₂ C' d hp c₂ room g band Z u gap m mark living distinct
    have count:=the_number_of_all_distinct_material_components_in_a_true_spiral_gap_is_bounded_by_its_five_inner_radius_area_ratio s (ap i) q d hp turns sp slim prod c₂ room g band mark living distinct
    let μ:=s.physicalRiemannianArea
    let S:=(X i) ⁻¹' ball (X i q) (5*C/κ i q)
    change (a i*κ i q)^2*μ.real S≤A at area
    change (m:ℝ)*Real.pi*(C/κ i q/2)^2≤(a i)^2*μ.real ((X i) ⁻¹' ball (X i q) (5*(C/κ i q))) at count
    rw [←mul_div_assoc] at count
    have multCount:=mul_le_mul_of_nonneg_left count (sq_nonneg (κ i q))
    have eq: (κ i q)^2*((m:ℝ)*Real.pi*(C/κ i q/2)^2)=(m:ℝ)*Q:=by
      have nk:κ i q ≠ 0:=pos.ne'
      dsimp only [Q]
      field_simp [nk]
    rw [eq] at multCount
    have b:(m:ℝ)*Q≤A:=multCount.trans (by convert area using 1;ring)
    exact ((le_div_iff₀ qp).mpr b).trans (by linarith)
  have allV:=capture q (mem_ball.mpr close) w.cut (by linarith only [w.radius.1,rp])
  refine ⟨q,pq.mono (min_le_left _ _),(le_max_left _ _).trans_lt big,pos,closer,fits,w,allV,?_⟩
  intro x xs m b ib fiber
  apply (a_uniform_bound_on_all_interleaving_components_at_a_true_original_core_bounds_all_distinct_actual_material_heights_between_its_turns_on_every_macroscopic_ray turns count) w.disk w.pointPair d8 fits w.graph w.band x xs b ib
  intro j
  obtain ⟨lo,hi,v,win,eq⟩:=fiber j
  exact ⟨lo,hi,v,allV win,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sample_near_a_genuine_nonzero_singularity_reaches_one_actual_macroscopic_cm_spiral_having_a_uniform_rank_bound_on_all_original_material_in_every_turn_gap_fiber_inside_a_fixed_physical_window
