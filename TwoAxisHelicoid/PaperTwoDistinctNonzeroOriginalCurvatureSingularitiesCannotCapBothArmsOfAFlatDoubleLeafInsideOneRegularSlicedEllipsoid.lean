import TwoAxisHelicoid.PaperAnyTwoRegularFlatPathsFromADoublePointHaveTwoPhysicalLiftsFromTheSameDistinctSeeds
import TwoAxisHelicoid.PaperEverySufficientlySmallPhysicalEllipsoidForbidsAnyDoubleMidpointWithArmsJoiningOnBothSides
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Distinct points of genuine curvature concentration on opposite sides
cannot both be accessible from the same regular flat double point in
one off-origin ellipsoid with a transverse middle slice. Paths are
allowed curved images. Only their ends may be singular. -/
theorem two_nonzero_raw_singularities_cannot_cap_both_arms_of_a_flat_double_point_in_one_original_ellipsoid_with_a_transverse_middle_slice
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){y:E3}(level:inner ℝ y m=c)
    (double:HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L y)
    (T:E3≃L[ℝ]E3)(o:E3){R:ℝ}(margin:R<‖o‖)(P:E3→L[ℝ]ℂ)(pm:P m=0)
    (β:Bool→C(unitInterval,E3))(base:∀k,β k 0=y)
    (inE:∀k t,T (β k t)∈ball o R)
    (plane:∀k (t:unitInterval),t<1 → inner ℝ (β k t) m=c ∧ β k t∉S)
    (ends:∀k,β k 1∈S ∧ β k 1≠0)
    (injective:∀k,Injective (P ∘ β k))
    (sides:∀k (t:unitInterval),0<t → 0<(if k then (1:ℝ) else -1)*((P (β k t)).re-(P y).re)):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    (∀ᶠ i in (l:Filter ℕ),IsLocalHomeomorphOn (P ∘ Z i)
      {p|T (Z i p)∈ball o R ∧ (P (Z i p)).re=(P y).re}) → False := by
  intro Z slice
  let E:=T ⁻¹' ball o R
  have eo:IsOpen E:=isOpen_ball.preimage T.continuous
  let sign(k:Bool):ℝ:=if k then 1 else -1
  let U(k:Bool):=E ∩ {w|0<sign k*((P w).re-(P y).re)}
  have prepare(k:Bool):∃r>0,ball (β k 1) r⊆U k ∧ ∃d>0,∃t:unitInterval,
      (0<t ∧ t<1) ∧ dist (β k t) (β k 1)<d/2 ∧
      ∀ᶠ i in atTop,∀u v:s.carrier,Z i u∈ball (β k 1) d→Z i v∈ball (β k 1) d→
        JoinedIn ((Z i) ⁻¹' ball (β k 1) r) u v := by
    have op:IsOpen (U k):=eo.inter (isOpen_lt continuous_const
      (continuous_const.mul ((Complex.continuous_re.comp P.continuous).sub continuous_const)))
    obtain ⟨r,rp,rs⟩:=Metric.isOpen_iff.mp op _ ⟨inE k 1,sides k 1 (show (0:ℝ)<1 by norm_num)⟩
    obtain ⟨d,dp,join⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball
      s A.positive sh (ends k).2 (blow _ (ends k).1) r rp
    have last:(1:unitInterval)∈closure (Ioo (0:unitInterval) 1):=by rw [closure_Ioo zero_ne_one];exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨t,nt,ht⟩:=mem_closure_iff_nhds.mp last _ ((β k).continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos dp)))
    exact ⟨r,rp,rs,d,dp,t,ht,nt,join⟩
  choose r rp rs d dp τ τI approach joins using prepare
  let cutoff(k:Bool):C(unitInterval,unitInterval):=⟨fun t=>t*(τ k),continuous_id.mul continuous_const⟩
  let B(k:Bool):=(β k).comp (cutoff k)
  have B0(k:Bool):B k 0=y:=by change β k (0*τ k)=y;rw [zero_mul,base]
  have Bt(k:Bool):B k 1=β k (τ k):=by change β k (1*τ k)=_;rw [one_mul]
  have pl(k:Bool)(t:unitInterval):inner ℝ (B k t) m=c ∧ B k t∉S:=plane k _ ((show t*τ k≤τ k from by rw [mul_comm];exact unitInterval.mul_le_left).trans_lt (τI k).2)
  have inj(k:Bool):Injective (P ∘ B k):=by
    intro t w eq
    have h := injective k (show (P ∘ β k) (t*τ k)=(P ∘ β k) (w*τ k) from eq)
    apply Subtype.ext
    exact mul_right_cancel₀ (show (τ k:ℝ)≠0 from (show (0:ℝ)<(τ k:ℝ) from (τI k).1).ne') (congrArg Subtype.val h)
  have up(k:Bool)(t:unitInterval)(ht:0<t):0<sign k*((P (B k t)).re-(P y).re):=
    sides k _ (show (0:ℝ)<(t:ℝ)*(τ k:ℝ) from mul_pos ht (τI k).1)
  let K:=range (B false) ∪ range (B true)
  have ck:IsCompact K:=(isCompact_range (B false).continuous).union (isCompact_range (B true).continuous)
  have contains (k:Bool)(t:unitInterval):B k t∈K:=by cases k;exact Or.inl (mem_range_self t);exact Or.inr (mem_range_self t)
  have sub:K⊆E:=by rintro _ (⟨t,rfl⟩|⟨t,rfl⟩);exact inE false _;exact inE true _
  obtain ⟨h,hp,tube⟩:=ck.exists_thickening_subset_open eo sub
  let ε:=min h (min (d false/2) (d true/2))
  have ep:0<ε:=lt_min hp (lt_min (half_pos (dp false)) (half_pos (dp true)))
  have le(k:Bool):ε≤d k/2:=by cases k;exact (min_le_right _ _).trans (min_le_left _ _);exact (min_le_right _ _).trans (min_le_right _ _)
  have length(x:E3)(b:ℝ):dist (x+b • m) x=|b|:=by simp [dist_eq_norm,norm_smul,Real.norm_eq_abs,flat.1]
  have ext(k:Bool)(t:unitInterval){b:ℝ}(hb:|b| < ε): B k t+b • m∈E:=tube (Metric.mem_thickening_iff.mpr
      ⟨B k t,contains k t,by rw [length];exact hb.trans_le (min_le_left _ _)⟩)
  have near(k:Bool){b:ℝ}(hb:|b| < ε):B k 1+b • m∈ball (β k 1) (d k):=by
    apply mem_ball.mpr
    apply (dist_triangle _ (B k 1) _).trans_lt
    rw [length,Bt]
    linarith only [hb.trans_le (le k),approach k]
  have lift:=any_two_regular_flat_paths_based_at_a_true_double_point_have_simultaneous_material_lifts_from_two_distinct_common_seeds
    s normal finer A regular hits outside flat level double B B0 pl ep
  have disk:=every_small_scaled_physical_ellipsoid_excludes_distinct_middle_hits_whose_tracks_are_capped_in_both_halfspaces s T A.positive sh o margin
  suffices absent : ∀ᶠ i in (l:Filter ℕ), False by exact absent.exists.choose_spec
  filter_upwards [lift,slice,finer disk,finer (joins false),finer (joins true)] with i hi baseReg diskI jL jR
  have join(k:Bool):∀u v:s.carrier,Z i u∈ball (β k 1) (d k)→Z i v∈ball (β k 1) (d k)→JoinedIn ((Z i) ⁻¹' ball (β k 1) (r k)) u v:=by
    cases k;exact jL;exact jR
  obtain ⟨p,q,different,b,d',_,sp,sq,arms⟩:=hi
  let H:=P ∘ Z i
  have project {p:s.carrier}{x:E3}{b:ℝ}(eq:Z i p=x+b • m):H p=P x:=by
    change P (Z i p)=_;rw [eq,map_add,map_smul,pm,smul_zero,add_zero]
  have hp0:=project sp
  have hq0:=project sq
  let V:=(Z i) ⁻¹' E
  have isV{p:s.carrier}:p∈V ↔ a i • T (coordinateToEuclidean (s.position p))∈ball o R:=by
    change T (a i • coordinateToEuclidean (s.position p))∈ball o R ↔ _
    rw [map_smul]
  have pV:p∈V:=by
    obtain ⟨G,F,u,v,g0,_,track⟩:=arms true
    have eq:Z i (G 0)=B true 0+u 0 • m:=(track 0).2.2.1
    rw [←g0];change Z i (G 0)∈E;rw [eq];exact ext _ _ (track 0).1
  have cZ:Continuous (Z i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  apply different
  apply diskI H (P.continuous.comp cZ)
    p q (isV.mp pV) (hp0.trans hq0.symm)
  · apply baseReg.mono
    rintro w ⟨wv,eq⟩
    exact ⟨isV.mpr wv,eq.trans (congrArg Complex.re hp0)⟩
  intro σ hs
  obtain ⟨k,sg⟩:∃k:Bool,sign k=σ:=by rcases hs with rfl|rfl;exact ⟨true,rfl⟩;exact ⟨false,rfl⟩
  obtain ⟨G,F,u,v,g0,f0,track⟩:=arms k
  change ∀t, |u t| < ε ∧ |v t| < ε ∧ Z i (G t)=B k t+u t • m ∧ Z i (F t)=B k t+v t • m at track
  have pg(t:unitInterval):H (G t)=P (B k t):=project (track t).2.2.1
  have pf(t:unitInterval):H (F t)=P (B k t):=project (track t).2.2.2
  have gi:Injective G:=fun t w eq=>inj k ((pg t).symm.trans ((congrArg H eq).trans (pg w)))
  have fi:Injective F:=fun t w eq=>inj k ((pf t).symm.trans ((congrArg H eq).trans (pf w)))
  refine ⟨G,F,g0,f0,gi,fi,?_,?_,?_⟩
  · intro t
    constructor
    · apply isV.mp;change Z i (G t)∈E;rw [(track t).2.2.1];exact ext _ _ (track t).1
    · apply isV.mp;change Z i (F t)∈E;rw [(track t).2.2.2];exact ext _ _ (track t).2.1
  · intro t ht;rw [←sg,hp0,pg,pf];exact ⟨up k t ht,up k t ht⟩
  · apply (join k _ _ ?_ ?_).mono
    · intro w hw
      obtain ⟨ev,pos⟩:=rs k hw
      exact ⟨isV.mp ev,by change 0<σ*((P (Z i w)).re-(H p).re);rw [←sg,hp0];exact pos⟩
    · rw [(track 1).2.2.1];exact near k (track 1).1
    · rw [(track 1).2.2.2];exact near k (track 1).2.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_nonzero_raw_singularities_cannot_cap_both_arms_of_a_flat_double_point_in_one_original_ellipsoid_with_a_transverse_middle_slice
