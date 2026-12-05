import TwoAxisHelicoid.PaperSmallExactRoundCylindersAboutAnActualCentralBlowdownSingularityHaveOneCompactRegularPhysicalBandContainingTheirEntireSurfaceIndependentThinPart
import TwoAxisHelicoid.PaperTheSameMovingExactNormalFiberOverEveryCompactRegularCentralPlaneRegionHasUnboundedMarkedMultiplicityUniformlyOverTheEntireIdealCircle
import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- On a fixed small punctured annulus about the nonzero first-merger column, the exact secondary-normal fibers carry every ideal label uniformly in the base point and label, with arbitrary finite multiplicity in an arbitrarily thin scaled slab. -/
theorem FirstMergerRawBlowdown.all_ideal_marks_occur_uniformly_with_arbitrary_multiplicity_on_each_fixed_rescaled_annulus_about_a_true_nonzero_column
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)(rR:r₀<R₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r₀,∀z:ℂ,r₀<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(ws:w∈D.P)(level:inner ℝ w m=0)
    {h τ:ℝ}(hp:0<h)(τp:0<τ)(small:τ*h<‖w‖){ε η:ℝ}(ep:0<ε)(ηp:0<η)(n:ℕ):
    let Z:=fun i (q:s.carrier)=>τ⁻¹ • (a i • coordinateToEuclidean (s.position q)-w)
    let J:=concentrationPlaneInclusion flat.1
    ∀ᶠ i in (D.l:Filter ℕ),∀z:ℂ,h⁻¹≤‖z‖→‖z‖≤h→∀v:RoundEndIdealCircle r₀,
      ∃F:Finset ℝ,F.card=n ∧ ∀b∈F,|b|<ε ∧ ∃q:s.carrier,
        Z i q=J z+b • m ∧ j q∈d.source ∧ dist (d (j q)) (v:ℂ)<η:=by
  classical
  intro Z J
  let K:=(fun z:ℂ=>w+J (τ • z)) '' (closedBall (0:ℂ) h ∩ {z|h⁻¹≤‖z‖})
  have compact:IsCompact K:=((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).image (continuous_const.add (J.continuous.comp (continuous_const_smul τ)))
  have regular(x:E3)(hx:x∈K):inner ℝ x m=0 ∧ x∉D.P:=by
    obtain ⟨z,⟨zh,hz⟩,rfl⟩:=hx
    have sz:0<‖z‖:=(inv_pos.mpr hp).trans_le hz
    have rad:‖τ • z‖=τ*‖z‖:=by rw [norm_smul,Real.norm_of_nonneg τp.le]
    have rr:0<‖τ • z‖:=rad ▸ mul_pos τp sz
    have less:‖τ • z‖<‖w‖:=by rw [rad];exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp zh) τp.le).trans_lt small
    obtain ⟨_,_,_,_,_,good,_⟩:=D.each_smaller_central_circle_around_its_genuine_unit_contact_has_a_fixed_compact_regular_physical_band flat ws level rr less
    exact good _ rfl
  obtain ⟨O,_,inc,mult⟩:=all_moving_ideal_angles_have_unbounded_multiplicity_on_all_moving_original_normal_fibers_near_a_regular_compact_central_plane_piece s rfl normal hS j jp d rpos rR ad target cofinal core lim D.finer D.marks.shrinks D.atlas D.origin D.singular D.regular D.hits D.outside flat K compact regular (mul_pos ep τp) ηp
  filter_upwards [mult n] with i all z lo hi v
  obtain ⟨F,fc,samples⟩:=all (w+J (τ • z)) (inc ⟨z,⟨mem_closedBall_zero_iff.mpr hi,lo⟩,rfl⟩) v
  have inj:Injective (fun x:ℝ=>x/τ):=by intro x y eq;exact (div_left_inj' τp.ne').mp eq
  refine ⟨F.image (fun x=>x/τ),(Finset.card_image_of_injective _ inj).trans fc,?_⟩
  intro b hb
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨sz,q,hit,source,label⟩:=samples u hu
  refine ⟨by rw [abs_div,abs_of_pos τp];exact (div_lt_iff₀ τp).mpr sz,q,?_,source,label⟩
  change τ⁻¹ • (a i • coordinateToEuclidean (s.position q)-w)=J z+(u/τ) • m
  change a i • coordinateToEuclidean (s.position q)=w+J (τ • z)+u • m at hit
  rw [hit,show w+J (τ • z)+u • m-w=J (τ • z)+u • m by abel,smul_add,map_smul,smul_smul,inv_mul_cancel₀ τp.ne',one_smul,smul_smul,div_eq_inv_mul]

/-- A single shrinking zoom, chosen on the original ultrafilter, has an actual curvature singularity at its origin. Uniformly on every compact horizontal annulus all exact fibers have unbounded multiplicity marked in every ideal window, at heights tending to zero in the secondary units. The underlying physical unit tends to infinity. -/
theorem FirstMergerRawBlowdown.some_intermediate_zoom_of_each_true_nonzero_column_has_a_genuine_central_curvature_concentration_and_unbounded_exact_fiber_multiplicity_for_all_ideal_marks_throughout_the_punctured_plane
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)(rR:r₀<R₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r₀,∀z:ℂ,r₀<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w m=0):
    let J:=concentrationPlaneInclusion flat.1
    ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧
      Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0) ∧
      (0:E3)∈ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ) ∧
      ∀δ>0,∀A:ℝ,∀ε>0,∀η>0,∀n:ℕ,∀ᶠ i in (D.l:Filter ℕ),
        ∀z:ℂ,δ≤‖z‖→‖z‖≤A→∀v:RoundEndIdealCircle r₀,
          ∃F:Finset ℝ,n≤F.card ∧ ∀b∈F,|b|<ε ∧ ∃q:s.carrier,
            (t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-w)=J z+b • m ∧
            j q∈d.source ∧ dist (d (j q)) (v:ℂ)<η:=by
  classical
  intro J
  let H:=fun n:ℕ=>(n:ℝ)+1
  have hp(n:ℕ):0<H n:=by dsimp only [H];positivity
  let T:=fun n:ℕ=>‖w‖/2/H n/H n
  have wp:=norm_pos_iff.mpr nz
  have tp(n:ℕ):0<T n:=div_pos (div_pos (half_pos wp) (hp n)) (hp n)
  have up(n:ℕ):T n*H n<‖w‖:=by
    dsimp only [T];rw [div_mul_cancel₀ _ (hp n).ne']
    apply (div_lt_iff₀ (hp n)).mpr
    have one:(1:ℝ)≤H n:=by dsimp only [H];linarith only [Nat.cast_nonneg (α:=ℝ) n]
    linarith only [mul_le_mul_of_nonneg_left one wp.le,wp]
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  let P:=fun n i=>a i<T n/H n ∧ (∃q:s.carrier,dist (X i q) w<T n/H n ∧ H n/T n<κ i q) ∧
    ∀z:ℂ,(H n)⁻¹≤‖z‖→‖z‖≤H n→∀v:RoundEndIdealCircle r₀,
       ∃F:Finset ℝ,F.card=n ∧ ∀b∈F,|b|<(H n)⁻¹ ∧ ∃q:s.carrier,
        (T n)⁻¹ • (X i q-w)=J z+b • m ∧ j q∈d.source ∧ dist (d (j q)) (v:ℂ)<(H n)⁻¹
  have each(n:ℕ):∀ᶠ i in (D.l:Filter ℕ),P n i:=by
    have ratio:=div_pos (tp n) (hp n)
    have coreHit:∀ᶠ i in (D.l:Filter ℕ),∃q:s.carrier,dist (X i q) w<T n/H n ∧ H n/T n<κ i q:=D.finer (D.singular w ws (ball w (T n/H n)) (ball_mem_nhds _ ratio) (H n/T n))
    exact ((D.marks.shrinks.mono_left D.finer).eventually_lt_const ratio).and (coreHit.and
      (D.all_ideal_marks_occur_uniformly_with_arbitrary_multiplicity_on_each_fixed_rescaled_annulus_about_a_true_nonzero_column normal hS j jp d rpos rR ad target cofinal core lim flat ws level (hp n) (tp n) (up n) (inv_pos.mpr (hp n)) (inv_pos.mpr (hp n)) n))
  obtain ⟨k,kg,pass⟩:=diverging_diagonal_of_eventually_each D.finer P each
  have grow:Tendsto (fun i=>H (k i)) (D.l:Filter ℕ) atTop:=(tendsto_atTop_mono (fun n:ℕ=>by dsimp only [H];linarith :∀n:ℕ,(n:ℝ)≤H n) tendsto_natCast_atTop_atTop).comp kg
  have little:Tendsto (fun i=>(H (k i))⁻¹) (D.l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  let t:=fun i=>T (k i)
  have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=by
    have lim0:=((little.const_mul (‖w‖/2)).mul little)
    simpa only [t,T,div_eq_mul_inv,mul_zero] using lim0
  have scaled:Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0):=squeeze_zero'
    (Eventually.of_forall fun i=>(div_pos (D.marks.positive i) (tp _)).le) (pass.mono fun i good=>by
      rw [div_le_iff₀ (tp (k i))]
      have h:=good.1.le
      simpa only [div_eq_inv_mul] using h) little
  refine ⟨t,fun i=>tp _,tz,scaled,?_,?_⟩
  · intro ε ep B
    filter_upwards [pass,little.eventually_lt_const ep,grow.eventually_gt_atTop B] with i good tiny big
    obtain ⟨q,near,high⟩:=good.2.1
    refine ⟨q,?_,?_⟩
    · rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tp _)).le,←dist_eq_norm]
      apply lt_trans _ tiny
      rw [←div_eq_inv_mul,div_lt_iff₀ (tp (k i))]
      simpa only [div_eq_inv_mul] using near
    · exact big.trans (by have eq: H (k i)<κ i q*t i:=(div_lt_iff₀ (tp (k i))).mp high;simpa only [mul_comm] using eq)
  · intro δ dp A ε ep η ηp n
    filter_upwards [pass,little.eventually_lt_const dp,little.eventually_lt_const ep,little.eventually_lt_const ηp,grow.eventually_ge_atTop A,kg.eventually_ge_atTop n] with i good low tiny close upper order
    intro z minz maxz v
    obtain ⟨F,fc,all⟩:=good.2.2 z (low.le.trans minz) (maxz.trans upper) v
    refine ⟨F,fc ▸ order,?_⟩
    intro b inF
    obtain ⟨sz,q,pos,src,lab⟩:=all b inF
    exact ⟨sz.trans tiny,q,pos,src,lab.trans close⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.all_ideal_marks_occur_uniformly_with_arbitrary_multiplicity_on_each_fixed_rescaled_annulus_about_a_true_nonzero_column
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.some_intermediate_zoom_of_each_true_nonzero_column_has_a_genuine_central_curvature_concentration_and_unbounded_exact_fiber_multiplicity_for_all_ideal_marks_throughout_the_punctured_plane
