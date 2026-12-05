import TwoAxisHelicoid.PaperAtEveryTrueNonzeroSingularityEveryOriginalSampleReachesACurvatureCoreWhoseEntirePhysicalWindowHasUniversalNormalizedAreaAtEachPrescribedRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

/-- Along a cofinal selection of the prescribed material samples, the same pointed blowup has
unit center curvature, and every fixed spatial ball eventually captures all its material with
bounded curvature, intrinsic path length and total physical area. -/
theorem any_material_sequence_approaching_a_nonzero_singularity_has_one_pointed_curvature_blowup_with_uniform_area_and_intrinsic_capture_in_every_fixed_ball
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (p:ℕ→s.carrier)(hits:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z)):
    let X:=fun i (w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    ∃(ι:ℕ→ℕ)(q:ℕ→s.carrier),Tendsto ι atTop atTop ∧
      Tendsto (fun j=>X (ι j) (q j)) atTop (𝓝 z) ∧
      (∀j,HasShortPhysicalPath (X (ι j)) (p (ι j)) (q j) (1/((j:ℝ)+1))) ∧
      let c:=fun j=>κ (ι j) (q j)
      let b:=fun j=>a (ι j)*c j
      let Y:=fun j (w:s.carrier)=>b j • (s.position w-s.position (q j))
      let Z:=fun j=>coordinateToEuclidean ∘ Y j
      Tendsto c atTop atTop ∧ (∀j,0<b j ∧ surfaceCurvatureScale (Y j) (q j)=1) ∧
      ∀T>0,∃C>0,∀ᶠ j in atTop,
        (b j)^2*s.physicalRiemannianArea.real ((Z j) ⁻¹' ball 0 T)≤
          (Real.pi/2)*(Real.cosh (2*(C+1))-1) ∧
        ∀w:s.carrier,‖Z j w‖<T → HasShortPhysicalPath (Z j) (q j) w C ∧ surfaceCurvatureScale (Y j) w≤2:=by
  intro X κ
  let δ:=fun j:ℕ=>1/((j:ℝ)+1)
  have dp(j:ℕ):0<δ j:=by dsimp only [δ];positivity
  have dz:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have pick(j:ℕ):∃i≥j,∃q:s.carrier,HasShortPhysicalPath (X i) (p i) q (δ j) ∧
      (j:ℝ)+1<κ i q ∧
      ∀w:s.carrier,HasShortPhysicalPath (X i) q w (((j:ℝ)+1)/κ i q) → κ i w≤2*κ i q:=by
    obtain ⟨h,hp,get⟩:=every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair s ap shr z nz sing (δ j) (dp j) ((j:ℝ)+1) (by positivity) ((j:ℝ)+1)
    obtain ⟨i,large,near,haveCore⟩:=((eventually_ge_atTop j).and ((hits.eventually (ball_mem_nhds z hp)).and get)).exists
    obtain ⟨q,path,big,_,ctrl⟩:=haveCore (p i) near
    exact ⟨i,large,q,path,big,ctrl⟩
  choose ι inc q path grow control using pick
  have it:Tendsto ι atTop atTop:=tendsto_atTop_mono inc tendsto_id
  have qz:Tendsto (fun j=>X (ι j) (q j)) atTop (𝓝 z):=by
    rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [dz.eventually_lt_const (half_pos ep),(hits.comp it).eventually (ball_mem_nhds z (half_pos ep))] with j small near
    change dist (X (ι j) (p (ι j))) z < ε/2 at near
    linarith only [dist_triangle (X (ι j) (q j)) (X (ι j) (p (ι j))) z,(path j).dist_le,small,near]
  refine ⟨ι,q,it,qz,path,?_⟩
  intro c b Y Z
  have cp(j:ℕ):0<c j:=lt_trans (by positivity:(0:ℝ)<(j:ℝ)+1) (grow j)
  have bp(j:ℕ):0<b j:=mul_pos (ap _) (cp _)
  have scale(j:ℕ)(w:s.carrier):surfaceCurvatureScale (Y j) w=κ (ι j) w/c j:=by
    have aeq:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap (ι j)) 0 w
    simp only [sub_zero] at aeq
    have eq:κ (ι j) w=surfaceCurvatureScale s.position w/a (ι j):=aeq
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal (bp j) (s.position (q j)) w,eq,div_div]
  have ct:Tendsto c atTop atTop:=tendsto_atTop_mono (fun j=>(show (j:ℝ)≤c j by linarith only [grow j])) tendsto_natCast_atTop_atTop
  refine ⟨ct,fun j=>⟨bp j,by rw [scale,show κ (ι j) (q j)=c j from rfl,div_self (cp j).ne']⟩,?_⟩
  intro T tp
  obtain ⟨C,J,up,jp,builder⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
  obtain ⟨B,_,get⟩:=builder s
  have far:Tendsto (fun j=>a (ι j)*B+J/c j) atTop (𝓝 0):=by
    simpa only [zero_mul,add_zero,comp_apply] using ((shr.comp it).mul_const B).add (tendsto_const_nhds.div_atTop ct)
  have nzp:0<‖z‖:=norm_pos_iff.mpr nz
  have room:∀ᶠ j in atTop,a (ι j)*B+J/c j<‖X (ι j) (q j)‖:=far.eventually_lt qz.norm nzp
  refine ⟨C,up,?_⟩
  filter_upwards [room,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C] with j free jc
  have ctrl(w:s.carrier)(route:HasShortPhysicalPath (X (ι j)) (q j) w ((C+1)/c j)):κ (ι j) w≤2*c j:=
    control j w (route.mono (div_le_div_of_nonneg_right (by linarith only [jc]) (cp j).le))
  have all:=get (a (ι j)) (ap _) (q j) (cp j) free.le ctrl
  have area:=the_entire_measured_physical_window_of_a_captured_curvature_core_has_universal_normalized_area s (ap (ι j)) (cp j) up (q j) ctrl (fun w near=>(all w near).1)
  have coord(w:s.carrier):Z j w=c j • (X (ι j) w-X (ι j) (q j)):=by
    dsimp only [Z,Y,comp_apply,b,X]
    rw [map_smul,map_sub,←smul_sub,smul_smul,mul_comm]
  have lens(u v:s.carrier):dist (Z j u) (Z j v)=c j*dist (X (ι j) u) (X (ι j) v):=by
    rw [coord,coord,dist_smul₀,Real.norm_of_nonneg (cp j).le,dist_sub_right]
  have near(w:s.carrier):‖Z j w‖<T ↔ dist (X (ι j) w) (X (ι j) (q j))<T/c j:=by
    rw [coord,norm_smul,Real.norm_of_nonneg (cp j).le,dist_eq_norm,lt_div_iff₀ (cp j),mul_comm]
  have same:(Z j) ⁻¹' ball 0 T=(X (ι j)) ⁻¹' ball (X (ι j) (q j)) (T/c j):=by
    ext w
    simpa only [mem_preimage,mem_ball,dist_zero_right] using near w
  refine ⟨same ▸ area,?_⟩
  intro w member
  obtain ⟨route,bound⟩:=all w ((near w).mp member)
  have path':=route.of_dist_scale (cp j) lens
  rw [mul_div_cancel₀ _ (cp j).ne'] at path'
  exact ⟨path',by rw [scale,div_le_iff₀ (cp j)];exact bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_material_sequence_approaching_a_nonzero_singularity_has_one_pointed_curvature_blowup_with_uniform_area_and_intrinsic_capture_in_every_fixed_ball
