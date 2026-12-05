import TwoAxisHelicoid.PaperOneIntermediateZoomAtEveryNonzeroFirstMergerColumnCarriesTruePositiveUnitCircleReturnsOfTheSameOddOpenRankWithEveryOriginalIdealLabelAndUniformSecondarySpeed
import TwoAxisHelicoid.PaperAmongAnyFiniteFamilyOfPositiveActualReturnsOfBoundedFullRankOnOneFiberAQuantifiedSubfamilyHasPairwiseStrictlySeparatedClosedReturnBands
import TwoAxisHelicoid.PaperEveryOpenIdealAngleWindowOfAnOriginalFiniteModulusCollarHasArbitrarilyManyUniformlySeparatedActualIdealMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval
/-- Positive dilation and horizontal recentering preserve the cardinality of the complete intervening normal fiber, counting every material height. -/
theorem a_positive_secondary_zoom_identifies_the_whole_open_original_normal_height_fiber_with_its_actual_secondary_normal_height_fiber
    {A:Type*}(X:A→E3)(m w:E3)(horizontal:inner ℝ w m=0){t:ℝ}(tp:0<t)(p q:A):
    let Z:=fun p=>(t⁻¹:ℝ) • (X p-w)
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun (Y:A→E3)=>{h:ℝ|h∈Ioo (inner ℝ (Y p) m) (inner ℝ (Y q) m) ∧ π (Y p)+h • m∈range Y}
    E Z=(fun h:ℝ=>t⁻¹*h) '' E X ∧ Nat.card (E Z)=Nat.card (E X) := by
  intro Z π E
  let T:=fun v:E3=>t⁻¹ • (v-w)
  have inj:Injective T:=fun x y eq=>sub_left_inj.mp (smul_right_injective E3 (inv_pos.mpr tp).ne' eq)
  have height(k:A):inner ℝ (Z k) m=t⁻¹*inner ℝ (X k) m:=by dsimp only [Z];rw [real_inner_smul_left,inner_sub_left,horizontal,sub_zero]
  have point(v:ℝ):T (π (X p)+v • m)=π (Z p)+(t⁻¹*v) • m:=by
    dsimp only [T,π]
    rw [height]
    dsimp only [Z]
    rw [smul_sub,smul_add,smul_sub,smul_smul,smul_smul,smul_sub]
    abel
  have iff(v:ℝ):t⁻¹*v∈E Z ↔ v∈E X:=by
    change (t⁻¹*v∈Ioo (inner ℝ (Z p) m) (inner ℝ (Z q) m) ∧ π (Z p)+(t⁻¹*v) • m∈range Z) ↔ _
    rw [height,height]
    constructor
    · rintro ⟨⟨lo,hi⟩,u,pos⟩
      refine ⟨⟨(mul_lt_mul_iff_right₀ (inv_pos.mpr tp)).mp lo,(mul_lt_mul_iff_right₀ (inv_pos.mpr tp)).mp hi⟩,u,inj ?_⟩
      exact pos.trans (point v).symm
    · rintro ⟨⟨lo,hi⟩,u,pos⟩
      exact ⟨⟨mul_lt_mul_of_pos_left lo (inv_pos.mpr tp),mul_lt_mul_of_pos_left hi (inv_pos.mpr tp)⟩,u,(congrArg T pos).trans (point v)⟩
  have surj:Surjective (fun x:ℝ=>t⁻¹*x):=by
    intro y
    exact ⟨t*y,by change t⁻¹*(t*y)=y;rw [←mul_assoc,inv_mul_cancel₀ tp.ne',one_mul]⟩
  have eq:E Z=(fun h:ℝ=>t⁻¹*h) '' E X:=by
    ext y
    constructor
    · obtain ⟨x,rfl⟩:=surj y
      exact fun hy=>⟨x,(iff x).mp hy,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact (iff x).mpr h
  have emb:Injective (fun x:ℝ=>t⁻¹*x):=fun _ _ h=>(mul_left_cancel₀ (inv_pos.mpr tp).ne' h)
  refine ⟨eq,?_⟩
  change (E Z).ncard=(E X).ncard
  rw [eq,emb.injOn.ncard_image]

/-- Strictly separated closed return bands of arbitrarily large cardinality occur in each ideal window of the genuine intermediate zoom. The numbered open rank is computed in the actual secondary fiber. -/
theorem FirstMergerRawBlowdown.one_genuine_intermediate_zoom_has_arbitrarily_many_strictly_disjoint_marked_closed_return_bands_of_one_odd_actual_secondary_open_rank
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)(rR:r₀<R₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r₀,∀z:ℂ,r₀<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w m=0)
    (β:ℝ):
    let P:=concentrationPlaneProjection flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    ∃(t:ℕ→ℝ)(e:ℝ)(k:ℕ),(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0) ∧
      (0:E3)∈ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ) ∧ (e=1 ∨ e= -1) ∧ Odd k ∧
      ∀ε>0,∀v:RoundEndIdealCircle r₀,∀V∈𝓝 (v:ℂ),∀n:ℕ,∀ᶠ i in (D.l:Filter ℕ),
        let Z:=fun p:s.carrier=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position p)-w)
        let E:=fun (p q:s.carrier)=>{h:ℝ|h∈Ioo (inner ℝ (Z p) m) (inner ℝ (Z q) m) ∧ π (Z p)+h • m∈range Z}
        ∃b:Fin n→C(unitInterval,s.carrier),Pairwise (fun g h=>Disjoint (range (b g)) (range (b h))) ∧
          (∀g h,g≠h→inner ℝ (Z (b g 1)) m < inner ℝ (Z (b h 0)) m ∨ inner ℝ (Z (b h 1)) m < inner ℝ (Z (b g 0)) m) ∧
          ∀g,(∀q:unitInterval,j (b g q)∈d.source ∧ d (j (b g q))∈V ∧ P (Z (b g q))=orientationRay ((β+e*q.val:ℝ):OrientationCircle) ∧
            |inner ℝ (Z (b g q)) m|<ε ∧ 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b g q))))|) ∧
            inner ℝ (Z (b g 0)) m < inner ℝ (Z (b g 1)) m ∧ (E (b g 0) (b g 1)).Finite ∧ Nat.card (E (b g 0) (b g 1))=k ∧
            ∀u v:unitInterval,dist (Z (b g u)) (Z (b g v))≤(8*Real.pi)*dist u v :=by
  classical
  intro P π
  obtain ⟨t,e,k,tp,tz,az,coreSing,sg,odd,turn⟩:=D.one_intermediate_zoom_retains_positive_unit_circle_returns_of_one_odd_exact_rank_and_bounded_secondary_speed_through_every_ideal_window normal hS j jp d rpos rR ad target cofinal core lim flat nz ws level β
  refine ⟨t,e,k,tp,tz,az,coreSing,sg,odd,?_⟩
  intro ε ep v V near n
  obtain ⟨η,ηp,ins⟩:=Metric.mem_nhds_iff.mp near
  let N':=n*(k+2)
  obtain ⟨u,δ,δp,close,apart⟩:=every_positive_round_end_ideal_window_contains_arbitrarily_large_finite_strictly_separated_families rpos v (half_pos ηp) N'
  let ξ:=min ε (min δ (η/2))
  have ξp:0<ξ:=lt_min ep (lt_min δp (half_pos ηp))
  filter_upwards [turn ξ ξp] with i all
  intro Z E
  choose b body up origFin origRank speed using fun g:Fin N'=>all (u g)
  have ang(g:Fin N')(q:unitInterval):dist (d (j (b g q))) (u g:ℂ)<ξ:=(body g q).2.1
  have dis:Pairwise (fun g h=>Disjoint (range (b g)) (range (b h))):=by
    intro g h ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,rfl⟩ ⟨s,eq⟩
    have aa:=ang h s
    rw [eq] at aa
    have gap:=apart g h ne
    have tr:=dist_triangle_right (u g:ℂ) (u h:ℂ) (d (j (b g q)))
    rw [dist_comm (u g:ℂ) (d (j (b g q))),dist_comm (u h:ℂ) (d (j (b g q)))] at tr
    have cut:ξ≤δ:=(min_le_right _ _).trans (min_le_left _ _)
    linarith only [gap,tr,ang g q,aa,cut,δp]
  let lo:=fun g=>inner ℝ (Z (b g 0)) m
  let hi:=fun g=>inner ℝ (Z (b g 1)) m
  let J:=concentrationPlaneInclusion flat.1
  let y:=J (orientationRay (β:OrientationCircle))
  let F:Set ℝ:={h|y+h • m∈range Z}
  have id(v:E3):J (P v)=π v:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply];rfl
  have foot(g:Fin N'):π (Z (b g 0))=y:=by
    rw [←id]
    apply congrArg J
    simpa only [show (0:unitInterval).val=(0:ℝ) from rfl,mul_zero,add_zero] using (body g 0).2.2.1
  have pos(g:Fin N'):Z (b g 0)=y+lo g • m:=by rw [←foot g];change _=_-_+_;abel
  have inj:Injective Z:=by
    intro p q h
    apply s.closedEmbedding.injective
    apply surfaceCartesianEquiv.symm.injective
    apply smul_right_injective E3 (D.marks.positive i).ne'
    apply sub_left_inj.mp
    exact smul_right_injective E3 (inv_pos.mpr (tp i)).ne' h
  have li:Injective lo:=by
    intro g h eq
    by_contra diff
    have same:b g 0=b h 0:=inj (by rw [pos g,pos h,eq])
    exact disjoint_left.mp (dis diff) (mem_range_self 0) ⟨0,same.symm⟩
  have secondary(g:Fin N'):(E (b g 0) (b g 1)).Finite ∧ Nat.card (E (b g 0) (b g 1))=k:=by
    obtain ⟨eq,card⟩:=a_positive_secondary_zoom_identifies_the_whole_open_original_normal_height_fiber_with_its_actual_secondary_normal_height_fiber (fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)) m w level (tp i) (b g 0) (b g 1)
    refine ⟨?_,card.trans (origRank g)⟩
    exact (congrArg Set.Finite eq).mpr ((origFin g).image (fun x:ℝ=>(t i)⁻¹*x))
  have cut(g:Fin N'):let A:={u:ℝ|u∈Ioo (lo g) (hi g) ∧ u∈F}
                     A.Finite ∧ Nat.card A≤k:=by
    intro A
    have eq:E (b g 0) (b g 1)=A:=by
      change {c:ℝ|c∈Ioo (lo g) (hi g) ∧ π (Z (b g 0))+c • m∈range Z}=A
      rw [foot];rfl
    exact ⟨eq ▸ (secondary g).1,eq ▸ (secondary g).2.le⟩
  obtain ⟨f,sep⟩:=a_finite_family_of_returns_with_a_common_bound_on_true_open_fiber_cardinalities_contains_many_strictly_separated_closed_return_bands lo hi li F (fun g=>⟨b g 0,pos g⟩) up cut
  refine ⟨b ∘ f,fun g h ne=>dis (fun eq=>ne (f.injective eq)),sep,?_⟩
  intro g
  refine ⟨fun q=>?_,up _,(secondary _).1,(secondary _).2,speed _⟩
  obtain ⟨src,_,foot',height,trans⟩:=body (f g) q
  have bound:=ang (f g) q
  have half:ξ≤η/2:=(min_le_right _ _).trans (min_le_right _ _)
  exact ⟨src,ins (mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith only [bound,close (f g),half] : dist (d (j (b (f g) q))) (u (f g):ℂ)+dist (u (f g):ℂ) (v:ℂ)<η))),foot',height.trans_le (min_le_left _ _),trans⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_secondary_zoom_identifies_the_whole_open_original_normal_height_fiber_with_its_actual_secondary_normal_height_fiber
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_genuine_intermediate_zoom_has_arbitrarily_many_strictly_disjoint_marked_closed_return_bands_of_one_odd_actual_secondary_open_rank
