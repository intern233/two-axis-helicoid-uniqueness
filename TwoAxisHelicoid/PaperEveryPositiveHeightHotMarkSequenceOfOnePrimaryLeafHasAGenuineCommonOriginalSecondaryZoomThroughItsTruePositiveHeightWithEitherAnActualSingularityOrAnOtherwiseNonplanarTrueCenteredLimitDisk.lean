import TwoAxisHelicoid.PaperACommonPhysicalScaleLimitOfHotPrimaryMarksAndActualTwiceRecenteredSynchedMaterialMarksRetainsTheTrueNormalizedPositionAndTheEntirePrescribedPositiveHeightInterval
import TwoAxisHelicoid.PaperAllCurvaturesOfTheOriginalMaterialThroughARegularPointOnAnyTrueFlatLimitGermTendToZeroInTheTranslatedSecondaryScale
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem a_shrinking_sequence_of_positive_height_hot_marks_on_one_fixed_primary_leaf_has_a_true_secondary_material_zoom_with_a_genuine_singularity_or_a_nonplanar_centered_disk_at_the_resampled_hot_position
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(ws:w∈D.P)(wh:inner ℝ w n=0){y:E3}(yr:y∈D.L\D.P)(x:ℕ→IntrinsicBlowdownLeaf D.atlas y)
    (T:ℕ→ℝ)(tp:∀j,0<T j)(tz:Tendsto T atTop (𝓝 0)){C ε:ℝ}(ep:0<ε):
    letI:=D.atlas.intrinsicLeafTopology yr
    letI:=D.atlas.intrinsicLeafChartedSpace yr
    let κ₁:=surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=y))
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    (∀j,dist (x j).position w≤C*T j) → (∀j,inner ℝ (x j).position n∈Icc (T j/4) (3*T j)) →
    (∀j,ε≤T j*κ₁ (x j)) →
    ∃k:ℕ→ℕ,Tendsto k (D.l:Filter ℕ) atTop ∧ ∃c v:ℕ→s.carrier,∃z:E3,
      let t:=fun i=>T (k i)
      let o:=fun i=>X i (c i)
      let b:=fun i=>a i/t i
      let Y:=fun i=>centeredCurvatureDilation s.position (c i) (b i)
      let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
      let e:=fun i=>((k i:ℝ)+1)⁻¹
      Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>t i*κ i (c i)) (D.l:Filter ℕ) atTop ∧
      ‖z‖≤C ∧ inner ℝ z n∈Icc (1/4:ℝ) 3 ∧
      Tendsto (fun i=>(t i)⁻¹ • ((x (k i)).position-w)) (D.l:Filter ℕ) (𝓝 z) ∧
      Tendsto (fun i=>coordinateToEuclidean (Y i (v i))) (D.l:Filter ℕ) (𝓝 z) ∧
      (∀ᶠ i in (D.l:Filter ℕ),ε/2<surfaceCurvatureScale (Y i) (v i)) ∧
      (∀ᶠ i in (D.l:Filter ℕ),∀u∈D.L,dist u w≤(k i:ℝ)+1 →
        ∃q:s.carrier,dist (coordinateToEuclidean (Y i q)) ((t i)⁻¹ • (u-w))≤2*e i) ∧
      (z∈S ∨ ∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=z ∧
        (∀ᶠ i in (D.l:Filter ℕ),Q.parameter i 0=v i) ∧
        ∀m:E3,‖m‖=1 → ∀h:ℝ,¬HasCenteredOriginalFlatGerm s c b D.l m h z):=by
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  intro κ₁ X κ bounded heights heat
  obtain ⟨k,kg,c,v,good⟩:=every_sequence_of_actual_marks_on_one_fixed_leaf_and_its_entire_expanding_compact_primary_support_windows_have_a_common_original_material_diagonal_at_any_chosen_positive_magnification_scales D ws yr x T tp
  let t:=fun i=>T (k i)
  let e:=fun i=>((k i:ℝ)+1)⁻¹
  let o:=fun i=>X i (c i)
  let b:=fun i=>a i/t i
  let Y:=fun i=>centeredCurvatureDilation s.position (c i) (b i)
  have tip(i):0<t i:=tp _
  have bip(i):0<b i:=div_pos (D.marks.positive i) (tip i)
  have et:Tendsto e (D.l:Filter ℕ) (𝓝 0):=by
    simpa only [e,Function.comp_def,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp kg
  have tt:Tendsto t (D.l:Filter ℕ) (𝓝 0):=tz.comp kg
  have ow:Tendsto o (D.l:Filter ℕ) (𝓝 w):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) (good.mono fun _ h=>h.1.le)
    simpa only [mul_zero] using tt.mul et
  have grow:Tendsto (fun i=>t i*κ i (c i)) (D.l:Filter ℕ) atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro R
    obtain ⟨N,hN⟩:=exists_nat_gt R
    filter_upwards [kg.eventually_ge_atTop N,good] with i ge hi
    exact (hN.trans_le (Nat.cast_le.mpr ge)).le.trans hi.2.1.le
  have phys(i q):coordinateToEuclidean (Y i q)=(t i)⁻¹ • (X i q-o i):=by
    dsimp only [Y,X,b,o,centeredCurvatureDilation]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  obtain ⟨z,zb,zh,primary,second⟩:=on_one_ultrafilter_resampling_both_the_core_and_a_primary_mark_with_vanishing_scale_relative_errors_preserves_its_true_normalized_position_and_positive_height_window D.l tip et wh (fun i=>bounded (k i))
    (fun i=>⟨by simpa only [t,one_div,div_eq_inv_mul,mul_one] using (heights (k i)).1,(heights (k i)).2⟩:∀i,inner ℝ (x (k i)).position n∈Icc ((1/4:ℝ)*t i) (3*t i))
    (good.mono fun _ h=>h.1.le) (good.mono fun _ h=>h.2.2.1.le)
  have zoom:Tendsto (fun i=>coordinateToEuclidean (Y i (v i))) (D.l:Filter ℕ) (𝓝 z):=second.congr fun i=>(phys i _).symm
  have heatActual:∀ᶠ i in (D.l:Filter ℕ),ε/2<surfaceCurvatureScale (Y i) (v i):=by
    filter_upwards [good,et.eventually_lt_const (half_pos ep)] with i hi small
    have approx:|t i*κ i (v i)-t i*κ₁ (x (k i))|<e i:=hi.2.2.2.1
    have sc:surfaceCurvatureScale (Y i) (v i)=t i*κ i (v i):=by
      rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (c i) (v i) (bip i)]
      have old:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) (0:Fin 3→ℝ) (v i)
      simp only [sub_zero] at old
      change _=t i*surfaceCurvatureScale (fun q=>a i • s.position q) (v i)
      rw [old];dsimp only [b];field_simp
    rw [sc]
    linarith only [(abs_lt.mp approx).1,heat (k i),small]
  refine ⟨k,kg,c,v,z,ow,grow,zb,zh,primary,zoom,heatActual,?_,?_⟩
  · filter_upwards [good] with i hi u ul ub
    obtain ⟨q,near⟩:=hi.2.2.2.2 u ul ub
    refine ⟨q,?_⟩
    rw [phys,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tip i)).le,←div_eq_inv_mul]
    apply (div_le_iff₀ (tip i)).mpr
    have algebra:X i q-o i-(u-w)=(X i q-u)+(w-o i):=by abel
    rw [algebra]
    have ub:=norm_add_le (X i q-u) (w-o i)
    have cen:dist (o i) w<t i*e i:=hi.1
    change dist (X i q) u<t i*e i at near
    rw [←dist_eq_norm,←dist_eq_norm,dist_comm w (o i)] at ub
    linarith only [ub,near,cen,mul_comm (t i) (e i)]
  · let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    by_cases sing:z∈S
    · exact Or.inl sing
    right
    obtain ⟨Q,cen,at0⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s c v D.l a t D.marks.positive tip sing zoom
    refine ⟨Q,cen,at0,?_⟩
    intro m un h flat
    have decay:=all_original_material_curvatures_at_marks_converging_to_a_regular_point_of_any_genuine_centered_planar_germ_tend_to_zero_in_the_secondary_scale s c v D.l a t D.marks.positive tip sing zoom un flat
    obtain ⟨i,small,large⟩:=((decay.eventually_lt_const (half_pos ep)).and heatActual).exists
    exact small.not_gt large
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_shrinking_sequence_of_positive_height_hot_marks_on_one_fixed_primary_leaf_has_a_true_secondary_material_zoom_with_a_genuine_singularity_or_a_nonplanar_centered_disk_at_the_resampled_hot_position
