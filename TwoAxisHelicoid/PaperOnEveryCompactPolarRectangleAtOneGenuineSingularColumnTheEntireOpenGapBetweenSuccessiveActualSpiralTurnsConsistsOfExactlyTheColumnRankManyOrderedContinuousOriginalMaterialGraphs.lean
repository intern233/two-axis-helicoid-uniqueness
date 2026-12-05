import TwoAxisHelicoid.PaperTheCompleteTrueNormalOpenMaterialSlabBetweenTwoOrderedOriginalSheetsOverASimplyConnectedParameterDomainIsExhaustedByOneGlobalOrderedFiniteArrayOfActualContinuousMaterialLifts
import TwoAxisHelicoid.PaperAnyTwoSmallRadiiAtOneGenuineNonzeroSingularityOfAnUnmarkedOriginalFlatLevelHaveExactlyTheSameSignedFullTrueNormalMonodromyOnAllTheirLowSheets
import Mathlib.Analysis.Convex.Contractible
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem every_compact_polar_rectangle_in_the_punctured_annulus_of_a_genuine_column_has_a_thin_material_spiral_whose_consecutive_turns_enclose_exactly_the_column_rank_many_globally_ordered_actual_material_graphs_exhausting_every_fiber
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {lo hi:ℝ}(lp:0<lo)(lh:lo≤hi)(small:hi<‖z‖){e:ℝ}{j:ℕ}(sg:e=1 ∨ e= -1)(jp:0<j)
    (owner:HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 lo e j)(B:ℝ)(b₀:0≤B){ε:ℝ}(ep:0<ε):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let H:=fun i (p:s.carrier)=>inner ℝ (X i p) m
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    let y:=fun x:ℝ×ℝ=>P z+x.1 • orientationRay (x.2:OrientationCircle)
    let K:=Icc lo hi ×ˢ Icc 0 B
    let D:=Icc lo hi ×ˢ Icc 0 (B+1)
    ∀ᶠ i in (l:Filter ℕ),∃G:ℝ×ℝ→s.carrier,∃g:Fin j→C(K,s.carrier),
      IsEmbedding (fun x:D=>G x.val) ∧
      (∀x∈D,P (X i (G x))=y x ∧ |H i (G x)-c|<ε ∧ inner ℝ m (N (coordinateToEuclidean (s.position (G x))))≠0) ∧
      (∀t k,P (X i (g t k))=y k.val ∧ inner ℝ m (N (coordinateToEuclidean (s.position (g t k))))≠0) ∧
      ∀k:K,let u:=H i (G k.val)
        let v:=H i (G (k.val.1,k.val.2+1))
        ((e=1 ∧ u<v) ∨ (e= -1 ∧ v<u)) ∧ StrictMono (fun t=>H i (g t k)) ∧
        range (fun t=>H i (g t k))={h:ℝ|h∈Ioo (min u v) (max u v) ∧ J (y k.val)+h • m∈range (X i)}:=by
  intro X H P J y K D
  let ray:=fun θ:ℝ=>orientationRay (θ:OrientationCircle)
  let Y:=fun x:ℝ×ℝ=>z+J (x.1 • ray x.2)
  have cy:Continuous Y:=by
    have cr:Continuous ray:=orientationRay_continuous.comp (by fun_prop)
    exact continuous_const.add (J.continuous.comp (continuous_fst.smul (cr.comp continuous_snd)))
  have plane(x:ℝ×ℝ):inner ℝ (Y x) m=c:=by
    have zero:inner ℝ (J (x.1 • ray x.2)) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    exact (inner_add_left _ _ _).trans (by rw [zero,add_zero,level])
  have domain(x:ℝ×ℝ)(hx:x∈K):Y x∉S:=by
    intro sy
    have pos:=lp.trans_le hx.1.1
    have sep:dist (Y x) z=x.1:=by
      rw [dist_eq_norm,show Y x-z=J (x.1 • ray x.2) by simp [Y],(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg pos.le,show ‖ray x.2‖=1 from orientationRay_norm _,mul_one]
    have ne:z≠Y x:=(dist_pos.mp (sep.trans_gt pos)).symm
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer shr A sing regular hits miss flat zs sy level (plane _) ne
    have incl:segment ℝ z (Y x)⊆closedBall z x.1:=(convex_closedBall z _).segment_subset (mem_closedBall_self pos.le) (mem_closedBall.mpr sep.le)
    have bnd:=mem_closedBall.mp (incl seg)
    rw [dist_zero_left] at bnd
    exact (hx.1.2.trans_lt small).not_ge bnd
  have compact:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,dp,tr⟩:=the_original_normal_is_transverse_throughout_a_uniform_band_over_any_compact_regular_flat_set s normal finer A regular hits miss flat (compact.image cy) (by rintro _ ⟨x,hx,rfl⟩;exact ⟨plane _,domain x hx⟩)
  obtain ⟨h,hp,data⟩:=owner
  let η:=min ε (min h δ)
  have ηp:0<η:=lt_min ep (lt_min hp dp)
  obtain ⟨τ,_,material⟩:=every_nonzero_singularity_in_one_true_flat_level_supports_an_embedded_original_polar_spiral_with_small_curvature_and_nearly_polar_normals_on_its_entire_material_band s normal finer shr A sing regular hits miss zs nz (level ▸ flat) lp lh small (B+1) ηp
  filter_upwards [tr,data,material] with i caps own ⟨G,em,body,ordering,_⟩
  let o:K:=⟨(lo,0),⟨le_rfl,lh⟩,le_rfl,b₀⟩
  let _ : ContractibleSpace K:=(show Convex ℝ K from (convex_Icc _ _).prod (convex_Icc _ _)).contractibleSpace ⟨o.val,o.property⟩
  let _ : LocallyPathConnectedSpace K:=(show Convex ℝ K from (convex_Icc _ _).prod (convex_Icc _ _)).locallyPathConnectedSpace
  let next:=fun x:ℝ×ℝ=>(x.1,x.2+1)
  have incl:K⊆D:=fun _ g=>⟨g.1,g.2.1,by linarith only [g.2.2]⟩
  have shift(k:K):next k.val∈D:=⟨k.property.1,by change 0≤k.val.2+1;linarith only [k.property.2.1],by change k.val.2+1≤B+1;linarith only [k.property.2.2]⟩
  let P₀:C(K,s.carrier):=⟨fun k=>G k.val,em.continuous.comp (continuous_subtype_val.subtype_mk (fun k=>incl k.property))⟩
  let P₁:C(K,s.carrier):=⟨fun k=>G (next k.val),em.continuous.comp ((show Continuous (fun k:K=>next k.val) from by dsimp [next];fun_prop).subtype_mk shift)⟩
  let base:C(K,ℂ):=⟨fun k=>y k.val,by
    have cr:Continuous ray:=orientationRay_continuous.comp (by fun_prop)
    exact continuous_const.add (((continuous_fst.comp continuous_subtype_val).smul (cr.comp (continuous_snd.comp continuous_subtype_val))))⟩
  let hgt:=fun x:ℝ×ℝ=>inner ℝ (X i (G x)-z) m
  have ht(x:ℝ×ℝ):H i (G x)-c=hgt x:=by change inner ℝ (X i (G x)) m-c=inner ℝ (X i (G x)-z) m;rw [inner_sub_left,level]
  have raw(x:ℝ×ℝ)(inD:x∈D):|hgt x|<η ∧ inner ℝ m (N (coordinateToEuclidean (s.position (G x))))≠0 ∧ X i (G x)=Y x+hgt x • m:=by
    have h:=body x inD
    exact ⟨h.1.trans_le (min_le_right _ _),h.2⟩
  have proj(x:ℝ×ℝ)(inD:x∈D):P (X i (G x))=y x:=by
    rw [(raw x inD).2.2]
    change P (z+J (x.1 • ray x.2)+hgt x • m)=_
    rw [P.map_add,P.map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero,P.map_add,(concentrationPlaneProjection_properties flat.1).1]
  have torus(θ:ℝ):ray (θ+1)=ray θ:=by change orientationRay ((θ+1:ℝ):OrientationCircle)=_;rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have same(k:K):y (next k.val)=y k.val:=by change P z+k.val.1 • ray (k.val.2+1)=_;rw [torus]
  have inArc(t:unitInterval):(lo,t.val)∈D:=⟨⟨le_rfl,lh⟩,t.property.1,by linarith only [t.property.2,b₀]⟩
  let arc:C(unitInterval,s.carrier):=⟨fun t=>G (lo,t.val),em.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk inArc)⟩
  let π:=fun x:E3=>x-inner ℝ x m • m
  let F:=fun p q:s.carrier=>{b:ℝ|b∈Ioo (H i p) (H i q) ∧ π (X i p)+b • m∈range (X i)}
  have iden:= one_transverse_counterclockwise_material_turn_identifies_both_the_signed_orientation_and_the_entire_return_rank_of_the_true_low_seed_monodromy_at_its_radius s normal (A.positive i) flat.1 (P z) lo e sg j arc (fun t=>⟨proj _ (inArc t),(raw _ (inArc t)).2.1⟩)
  have recognized: (e=1 ∧ H i (P₀ o)<H i (P₁ o) ∧ Nat.card (F (P₀ o) (P₁ o))=j) ∨
      (e= -1 ∧ H i (P₁ o)<H i (P₀ o) ∧ Nat.card (F (P₁ o) (P₀ o))=j):=by
    have one:P₁ o=arc 1:=by change G (lo,0+1)=G (lo,1);rw [zero_add]
    rw [one]
    apply iden
    intro p pp
    rcases pp with rfl|rfl
    · apply own _ _ ((raw _ (inArc 0)).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      exact (raw _ (inArc 0)).2.2
    · apply own _ _ ((raw _ (inArc 1)).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have endEq:= (raw _ (inArc 1)).2.2
      change X i (G (lo,1))=z+J (lo • ray 1)+hgt (lo,1) • m at endEq
      have endRay:ray 1=ray 0:=by simpa only [zero_add] using torus 0
      rw [endRay] at endEq
      exact endEq
  have asc:(∀k:K,H i (P₀ k)<H i (P₁ k)) ∨ (∀k:K,H i (P₁ k)<H i (P₀ k)):=by
    have kD(k:K):k.val∈Icc lo hi ×ˢ Icc 0 (B+1-1):=by rw [add_sub_cancel_right];exact k.property
    rcases ordering with inc|dec
    · left;intro k
      have h:hgt k.val<hgt (next k.val):=inc k.val (kD k)
      rw [←ht,←ht] at h
      change H i (G k.val)<H i (G (next k.val))
      linarith only [h]
    · right;intro k
      have h:hgt (next k.val)<hgt k.val:=dec k.val (kD k)
      rw [←ht,←ht] at h
      change H i (G (next k.val))<H i (G k.val)
      linarith only [h]
  let L:=if e=1 then P₀ else P₁
  let U:=if e=1 then P₁ else P₀
  have sorted:(∀k:K,H i (L k)<H i (U k)) ∧ Nat.card (F (L o) (U o))=j:=by
    rcases recognized with ⟨pos,up,rank⟩|⟨neg,down,rank⟩
    · simp only [L,U,pos,ite_true]
      exact ⟨asc.resolve_right (fun h=>up.not_gt (h o)),rank⟩
    · have ne:e≠1:=by rw [neg];norm_num
      simp only [L,U,ne,ite_false]
      exact ⟨asc.resolve_left (fun h=>down.not_gt (h o)),rank⟩
  have props(k:K):P (X i (L k))=base k ∧ P (X i (U k))=base k ∧ |H i (L k)-c|<δ ∧ |H i (U k)-c|<δ:=by
    have l₀:P (X i (P₀ k))=base k:=proj _ (incl k.property)
    have l₁:P (X i (P₁ k))=base k:=(proj _ (shift k)).trans (same k)
    have h₀:|H i (P₀ k)-c|<δ:=by change |H i (G k.val)-c|<δ;rw [ht];exact (raw _ (incl k.property)).1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h₁:|H i (P₁ k)-c|<δ:=by change |H i (G (next k.val))-c|<δ;rw [ht];exact (raw _ (shift k)).1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    by_cases pos:e=1
    · simpa only [L,U,pos,ite_true] using And.intro l₀ ⟨l₁,h₀,h₁⟩
    · simpa only [L,U,pos,ite_false] using And.intro l₁ ⟨l₀,h₁,h₀⟩
  have ident(x:E3):J (P x)=π x:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm ((normalReferencePlane m).orthogonalProjectionOnto x)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply];rfl
  have baseProj(k:K):P (Y k.val)=base k:=by change P (z+J (k.val.1 • ray k.val.2))=_;rw [P.map_add,(concentrationPlaneProjection_properties flat.1).1];rfl
  let E:=fun k:K=>{t:ℝ|t∈Ioo (H i (L k)) (H i (U k)) ∧ J (base k)+t • m∈range (X i)}
  have eq:E o=F (L o) (U o):=by change {t:ℝ|t∈Ioo (H i (L o)) (H i (U o)) ∧ J (base o)+t • m∈range (X i)}=_;rw [←(props o).1,ident]
  have count:Nat.card (E o)=j:=(congrArg (fun S:Set ℝ=>Nat.card S) eq).trans sorted.2
  have fin:(E o).Finite:=Set.finite_of_ncard_pos (jp.trans_eq count.symm)
  obtain ⟨g,gp,mono,all⟩:=the_entire_finite_open_fiber_between_two_ordered_original_normal_sheets_over_a_simply_connected_domain_is_exhausted_by_global_strictly_ordered_continuous_actual_material_sheets s normal (A.positive i) flat.1 base L U o (fun k=>⟨sorted.1 k,(props k).1,(props k).2.1⟩)
    (fun k t interval w atW=>by
      have thin:|t-c|<δ:=abs_lt.mpr ⟨by linarith only [interval.1,(abs_lt.mp (props k).2.2.1).1],by linarith only [interval.2,(abs_lt.mp (props k).2.2.2).2]⟩
      apply caps _ ⟨k.val,k.property,rfl⟩ (t-c) thin w
      change J (base k)+t • m=X i w at atW
      change Y k.val+(t-c) • m=X i w
      rw [←atW,←baseProj,ident]
      change Y k.val+(t-c) • m=Y k.val-inner ℝ (Y k.val) m • m+t • m
      rw [plane];module) fin count
  refine ⟨G,g,em,?_,gp,?_⟩
  · intro x inD
    refine ⟨proj x inD,?_,(raw x inD).2.1⟩
    rw [ht];exact (raw x inD).1.trans_le (min_le_left _ _)
  · intro k
    let u:=H i (P₀ k)
    let v:=H i (P₁ k)
    change ((e=1 ∧ u<v) ∨ (e= -1 ∧ v<u)) ∧ StrictMono (fun t=>H i (g t k)) ∧ range (fun t=>H i (g t k))={h:ℝ|h∈Ioo (min u v) (max u v) ∧ J (base k)+h • m∈range (X i)}
    have sign: (e=1 ∧ u<v) ∨ (e= -1 ∧ v<u):=by
      rcases sg with pos|neg
      · exact Or.inl ⟨pos,by change H i (P₀ k)<H i (P₁ k);simpa only [L,U,pos,ite_true] using sorted.1 k⟩
      · have ne:e≠1:=by rw [neg];norm_num
        exact Or.inr ⟨neg,by change H i (P₁ k)<H i (P₀ k);simpa only [L,U,ne,ite_false] using sorted.1 k⟩
    refine ⟨sign,mono k,?_⟩
    have result:range (fun t=>H i (g t k))=E k:=all k
    rcases sign with ⟨pos,ord⟩|⟨neg,ord⟩
    · rw [min_eq_left ord.le,max_eq_right ord.le]
      simpa only [E,L,U,pos,ite_true,u,v] using result
    · have ne:e≠1:=by rw [neg];norm_num
      rw [min_eq_right ord.le,max_eq_left ord.le]
      simpa only [E,L,U,ne,ite_false,u,v] using result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_polar_rectangle_in_the_punctured_annulus_of_a_genuine_column_has_a_thin_material_spiral_whose_consecutive_turns_enclose_exactly_the_column_rank_many_globally_ordered_actual_material_graphs_exhausting_every_fiber
