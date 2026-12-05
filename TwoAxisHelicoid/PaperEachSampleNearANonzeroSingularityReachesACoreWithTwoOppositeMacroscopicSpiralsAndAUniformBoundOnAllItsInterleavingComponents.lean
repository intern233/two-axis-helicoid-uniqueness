import TwoAxisHelicoid.PaperAllMaterialComponentsBetweenTheTurnsOfACapturedOriginalDiskSpiralHaveUniformlyBoundedNumberInTheSameFiveInnerRadiusWindow
import TwoAxisHelicoid.PaperEveryActualControlledOriginalCurvatureCoreHasTwoStrictlyOppositelyOrientedMacroscopicInterleavingSheetsAndShortPathsToBoth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold ENNReal

/-- Count the complete material gap for any admissible CM disk data based at the stated original center and inner scale. -/
def OriginalSpiralGapComponentBound (s:PaperSurface)(a:ℝ)(q:s.carrier)(ℓ:ℝ)(n:ℕ)(σ M:ℝ):Prop:=
  ∀{V:Set s.carrier}{t β R C₁ C₂ C₃:ℝ}
    (d:ThinSlabVerticalDisk s.carrier (fun v=>a • s.position v-a • s.position q) V t β)
    (_:ThinSlabPairIII11 d C₁ 8 q ℓ),8≤C₂ → 8*C₂*100*ℓ<R →
    ∀(g:ThinSlabPairGraph d q ℓ R n σ C₂ C₃)(band:GenuineOriginalTurnGapGeometry d g),
    let Z:=fun v=>band.frame (a • s.position v-a • s.position q)
    let u:=fun x:ℝ×ℝ=>band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    let gap:=otherHalfBandSpace ((3/4:ℝ)*ℓ) ((7/24:ℝ)*R/C₂) (g.α+Real.pi/2)
      (g.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2) u
    ∀{m:ℕ}(mark:Fin m→s.carrier), (∀i,mark i∈V ∧ Z (mark i)∈gap) →
      (∀i j,i≠j → Z (mark j)∉connectedComponentIn (gap∩Z '' V) (Z (mark i))) → (m:ℝ)≤M

/-- Any chosen material seed near the singularity reaches one arbitrarily large curvature center which both supports a macroscopic opposite pair and controls the number of all components of every admissible interleaving gap at that center. -/
theorem every_actual_sample_near_a_nonzero_singularity_reaches_a_macroscopic_original_spiral_core_with_a_uniform_number_of_all_interleaving_components
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    {n:ℕ}(turns:24≤n){η:ℝ}(ηp:0<η):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ L C M:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧ 0<M ∧
      ∀ν:E3→E3,IsGeometricUnitNormalField s.image ν → ∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧
          Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) q (C/κ i q) L n σ) ∧
          OriginalSpiralGapComponentBound s (a i) q (C/κ i q) n σ M:=by
  intro X κ
  obtain ⟨σ₀,s₀,pairs⟩:=every_controlled_intrinsic_blowup_core_has_two_genuine_macroscopic_sheets_with_globally_opposite_geometric_orientation
  let E:=2*Real.pi*(n:ℝ)+1
  have Ep:0<E:=by dsimp [E];positivity
  let σ:=min (min σ₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))
  have sp:0<σ:=lt_min (lt_min s₀ ηp) (lt_min (by norm_num) (div_pos (by norm_num) Ep))
  have smin:σ≤σ₀:=(min_le_left _ _).trans (min_le_left _ _)
  have sη:σ≤η:=(min_le_left _ _).trans (min_le_right _ _)
  have slim:σ≤1/1000:=(min_le_right _ _).trans (min_le_left _ _)
  have total:= (le_div_iff₀ Ep).mp ((min_le_right (min σ₀ η) (min (1/1000:ℝ) ((1/100:ℝ)/E))).trans (min_le_right _ _))
  have prod:2*Real.pi*(n:ℝ)*σ≤1/100:=by change σ*E≤1/100 at total;dsimp only [E] at total;nlinarith only [total,sp]
  obtain ⟨C,D,C₃,U,J,c1,d8,_,up,jp,all⟩:=pairs turns sp slim smin prod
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
  refine ⟨σ,R/(2*D),C,A/Q+1,sp,sη,by positivity,c1,by linarith only [div_nonneg an qp.le],?_⟩
  intro ν normal θ ep H
  let G:=max H ((J+F+8*D*100*C+U)/R)
  let W:=max (U+1) (V+1)
  have wp:0<W:=lt_of_lt_of_le (by linarith :0<U+1) (le_max_left _ _)
  obtain ⟨h,hp,cores⟩:=every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair s ap shr z nz sing (min θ R) (lt_min ep rp) W wp G
  have lim:∀ᶠ i in atTop,a i*B<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ rp
  have lim':∀ᶠ i in atTop,a i*B'<R:=(tendsto_order.mp (show Tendsto (fun i=>a i*B') atTop (𝓝 0) by simpa using shr.mul_const B')).2 _ rp
  refine ⟨min h R,lt_min hp rp,?_⟩
  filter_upwards [cores,lim,lim'] with i select limit limit'
  intro p pn
  obtain ⟨q,pq,big,pos,ctrl⟩:=select p (ball_subset_ball (min_le_left _ _) pn)
  have mult: J+F+8*D*100*C+U<κ i q*R:=(div_lt_iff₀ rp).mp ((le_max_right H _).trans_lt big)
  have extra:0<8*D*100*C:=by positivity
  have j:J/κ i q<R:=(div_lt_iff₀ pos).mpr (by linarith only [mult,extra,up,fp,mul_comm (κ i q) R])
  have f:F/κ i q<R:=(div_lt_iff₀ pos).mpr (by linarith only [mult,extra,up,jp,mul_comm (κ i q) R])
  have v:U/κ i q<R:=(div_lt_iff₀ pos).mpr (by linarith only [mult,extra,jp,fp,mul_comm (κ i q) R])
  have fits:8*D*100*(C/κ i q)<R:=by rw [←mul_div_assoc,div_lt_iff₀ pos];linarith only [mult,jp,fp,up,mul_comm (κ i q) R]
  have near:dist (X i p) z<R:=(mem_ball.mp pn).trans_le (min_le_right _ _)
  have close:dist (X i q) z<2*R:=by linarith only [dist_triangle (X i q) (X i p) z,pq.dist_le,near,min_le_right θ R]
  have lower:‖z‖≤dist (X i q) z+‖X i q‖:=by simpa only [dist_zero_right,dist_comm z (X i q)] using dist_triangle z (X i q) 0
  have far:a i*B+5*R+J/κ i q≤‖X i q‖:=by dsimp only [R] at *;linarith only [lower,limit,j,close,norm_nonneg z]
  have far':a i*B'+F/κ i q≤‖X i q‖:=by dsimp only [R] at *;linarith only [lower,limit',f,close,norm_nonneg z]
  have cU(w:s.carrier)(path:HasShortPhysicalPath (X i) q w ((U+1)/κ i q)):κ i w≤2*κ i q:=
    ctrl w (path.mono (div_le_div_of_nonneg_right (le_max_left _ _) pos.le))
  have cV(w:s.carrier)(path:HasShortPhysicalPath (X i) q w ((V+1)/κ i q)):κ i w≤2*κ i q:=
    ctrl w (path.mono (div_le_div_of_nonneg_right (le_max_right _ _) pos.le))
  obtain ⟨P,_⟩:=gen ν normal (a i) (ap i) R rp q far pos fits v cU
  have short:=get (a i) (ap i) q pos far' cV
  have area:=the_entire_measured_physical_window_of_a_captured_curvature_core_has_universal_normalized_area s (ap i) pos vp q cV (fun w near=>(short w near).1)
  refine ⟨q,pq.mono (min_le_left _ _),(le_max_left _ _).trans_lt big,pos,⟨P⟩,?_⟩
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
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_sample_near_a_nonzero_singularity_reaches_a_macroscopic_original_spiral_core_with_a_uniform_number_of_all_interleaving_components
