import TwoAxisHelicoid.PaperTwoTrueTransverseEndsInBothSingularPoleFibersOfOneOriginalBlowdown
import TwoAxisHelicoid.PaperTwoOppositeSingularFibersOnlyShareTheEndsOfTheTrueTransverseLine
import TwoAxisHelicoid.PaperTwoConnectedIdealFibersMeetingOnlyAtTwoEndsCoverTheCircle
import TwoAxisHelicoid.PaperWholeIdealFiberAtActualSingularPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- There is one and the same blowdown on which the original ideal
circle is exactly the union of the two singular unit-pole fibers. Their
intersection is precisely the two distinct actual transverse ray ends,
and their individual memberships are detected by one continuous sign. -/
theorem no_fill_one_raw_blowdown_realizes_the_entire_ideal_circle_exactly_at_two_opposite_singular_poles
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m n:E3)(Γ:ℝ→M)(u v:RoundEndIdealCircle r),
      ((m=e1 ∧ n=e3) ∨ (m=e3 ∧ n=e1)) ∧ (∀t,(Γ t:E3)=t • n) ∧
      Tendsto (d ∘ Γ) atTop (𝓝 (u:ℂ)) ∧ Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (v:ℂ)) ∧ u≠v ∧
      ∃(a:ℕ→ℝ)(S L:Set E3)(l:Ultrafilter ℕ)(A:BlowdownRegularAtlas s a l S L),
      Tendsto a atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (0:E3)∈S ∧
    (∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p) ∧
    (∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B) ∧
    (∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V) ∧
    (∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) ∧ IsFlatBlowdownPlane A m 0 ∧ m∈S ∧ -m∈S ∧
      let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
      ∃g:RoundEndIdealCircle r→ℝ,Continuous g ∧ (∀w,g w=0 ↔ w=v ∨ w=u) ∧
      (∀w:RoundEndIdealCircle r,((w:ℂ)∈F m ↔ 0≤g w) ∧ ((w:ℂ)∈F (-m) ↔ g w≤0)) ∧
      F m∪F (-m)=sphere 0 r ∧ F m∩F (-m)={(u:ℂ),(v:ℂ)}:=by
  let _:=S
  obtain ⟨m,n,Γ,u,v,axes,ray,up,down,uv,a,P,L,l,A,sh,finer,org,blow,reg,hits,outside,flat,sp,sn,upP,upN,dnP,dnN⟩:=
    no_fill_yields_one_raw_blowdown_sharing_both_true_transverse_marks_at_its_two_singular_poles
      s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  have axis:m=e1 ∨ m=e3:=axes.imp And.left And.left
  have ax:x1Axis⊆M:=by
    rintro _ ⟨t,rfl⟩;obtain ⟨q,eq⟩:=horizontal t;rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  have az:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩;obtain ⟨q,eq⟩:=vertical t;rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  obtain ⟨g,gc,zeros,matchSign⟩:=real_opposite_unit_pole_fibers_use_only_the_true_transverse_ends_for_their_common_marks
    s ⟨s,hs⟩ j jp normal hS ax az d rp rr atlas core target rad cofinal axis axes Γ ray u v up down
  have sign:=matchSign a l finer A.positive sh (blow m sp) (blow (-m) sn)
  let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
  have mn:m≠0:=by intro e;have z:=flat.1;rw [e,norm_zero] at z;norm_num at z
  have fiber(z:E3)(nz:z≠0)(ss:z∈P):=raw_nonzero_singular_point_has_compact_connected_material_ideal_fiber s j jp d core rad a A.positive sh l finer nz (blow z ss)
  obtain ⟨_,cP,rP⟩:=fiber _ mn sp
  obtain ⟨_,cN,rN⟩:=fiber _ (neg_ne_zero.mpr mn) sn
  have only(z:ℂ)(hp:z∈F m)(hn:z∈F (-m)):z=(u:ℂ) ∨ z=(v:ℂ):=by
    let w:RoundEndIdealCircle r:=⟨z,mem_sphere_zero_iff_norm.mp (rP hp)⟩
    have val: g w=0:=le_antisymm ((sign w).2 hn) ((sign w).1 hp)
    exact ((zeros w).mp val).symm.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have cover:=two_connected_ideal_fibers_meeting_only_at_two_distinct_ends_cover_the_round_circle rp cP.isPreconnected cN.isPreconnected
    (fun z hz=>mem_sphere_zero_iff_norm.mp (rP hz)) (fun z hz=>mem_sphere_zero_iff_norm.mp (rN hz)) (fun e=>uv (Subtype.ext e)) upP upN dnP dnN only
  refine ⟨m,n,Γ,u,v,axes,ray,up,down,uv,a,P,L,l,A,sh,finer,org,blow,reg,hits,outside,flat,sp,sn,g,gc,zeros,?_,?_,?_⟩
  · intro w
    have both0(gw:g w=0):(w:ℂ)∈F m ∧ (w:ℂ)∈F (-m):=by
      rcases (zeros w).mp gw with rfl|rfl
      · exact ⟨dnP,dnN⟩
      · exact ⟨upP,upN⟩
    have side:=cover w w.property
    refine ⟨⟨(sign w).1,?_⟩,⟨(sign w).2,?_⟩⟩
    · intro nonneg
      rcases nonneg.eq_or_lt with h|h
      · exact (both0 h.symm).1
      · exact side.resolve_right fun hw=>h.not_ge ((sign w).2 hw)
    · intro nonpos
      rcases nonpos.eq_or_lt with h|h
      · exact (both0 h).2
      · exact side.resolve_left fun hw=>h.not_ge ((sign w).1 hw)
  · exact Subset.antisymm (union_subset rP rN) (fun z hz=>cover z (mem_sphere_zero_iff_norm.mp hz))
  · ext z
    change (z∈F m ∧ z∈F (-m)) ↔ z=(u:ℂ) ∨ z=(v:ℂ)
    constructor
    · rintro ⟨a,b⟩;exact only z a b
    · rintro (rfl|rfl)
      · exact ⟨upP,upN⟩
      · exact ⟨dnP,dnN⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_one_raw_blowdown_realizes_the_entire_ideal_circle_exactly_at_two_opposite_singular_poles
