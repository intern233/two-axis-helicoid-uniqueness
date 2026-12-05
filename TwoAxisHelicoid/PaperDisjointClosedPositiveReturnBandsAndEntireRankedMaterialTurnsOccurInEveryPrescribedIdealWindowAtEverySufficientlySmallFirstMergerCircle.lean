import TwoAxisHelicoid.PaperEveryIdealWindowOnTheNonfillableOriginalEndContainsArbitrarilyManyPairwiseDisjointGenuinePositiveRoundMaterialTurnsWithOneCommonExactFullRankAtEachFirstMerger
import TwoAxisHelicoid.PaperAmongAnyFiniteFamilyOfPositiveActualReturnsOfBoundedFullRankOnOneFiberAQuantifiedSubfamilyHasPairwiseStrictlySeparatedClosedReturnBands
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal NNReal unitInterval
/-- The full-rank estimate lets the complete closed gaps between starts
and finishes be separated, while all curves stay in the given ideal window. -/
theorem FirstMergerRawBlowdown.every_ideal_window_carries_arbitrarily_many_full_round_original_turns_with_strictly_disjoint_closed_return_bands_and_the_same_exact_rank
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r₀ R₀:ℝ}(rpos:0<r₀)(rR:r₀<R₀)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r₀<‖z‖ ∧ ‖z‖<R₀})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r₀,∀z:ℂ,r₀<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r₀))
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w m=0):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun i (p q:s.carrier)=>{h:ℝ|h∈Ioo (inner ℝ (X i p) m) (inner ℝ (X i q) m) ∧ π (X i p)+h • m∈range (X i)}
    ∃R M:ℝ,0<R ∧ 0<M ∧ ∀r∈Ioc (0:ℝ) R,∃(e:ℝ)(k:ℕ),(e=1 ∨ e= -1) ∧ (k:ℝ)≤M ∧
      ∀β:ℝ,∀ε>0,∀v:RoundEndIdealCircle r₀,∀V∈𝓝 (v:ℂ),∀n:ℕ,∀ᶠ i in (D.l:Filter ℕ),
        ∃b:Fin n→C(unitInterval,s.carrier),Pairwise (fun g h=>Disjoint (range (b g)) (range (b h))) ∧
        (∀g h,g≠h→inner ℝ (X i (b g 1)) m < inner ℝ (X i (b h 0)) m ∨
          inner ℝ (X i (b h 1)) m < inner ℝ (X i (b g 0)) m) ∧
        ∀g,(∀t:unitInterval,j (b g t)∈d.source ∧ d (j (b g t))∈V ∧
          P (X i (b g t))=P w+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
          |inner ℝ (X i (b g t)) m|<ε) ∧
          inner ℝ (X i (b g 0)) m < inner ℝ (X i (b g 1)) m ∧
          (E i (b g 0) (b g 1)).Finite ∧ Nat.card (E i (b g 0) (b g 1))=k ∧
          eVariationOn (X i ∘ b g) univ≤ENNReal.ofReal (8*Real.pi*r):=by
  classical
  intro X P π E
  obtain ⟨R,M,rp,mp,turns⟩:=D.every_ideal_window_has_arbitrarily_many_disjoint_actual_positive_round_material_turns_of_the_same_full_rank_at_any_fixed_ray normal hS j jp d rpos rR ad target cofinal core lim flat nz ws level
  refine ⟨R,M,rp,mp,?_⟩
  intro r rr
  obtain ⟨e,k,sign,bnd,all⟩:=turns r rr
  refine ⟨e,k,sign,bnd,?_⟩
  intro β ε ep v V near n
  filter_upwards [all β ε ep v V near (n*(k+2))] with i ⟨b,dis,body⟩
  let lo:=fun g=>inner ℝ (X i (b g 0)) m
  let hi:=fun g=>inner ℝ (X i (b g 1)) m
  let J:=concentrationPlaneInclusion flat.1
  let y:=J (P w+r • orientationRay (β:OrientationCircle))
  let F: Set ℝ:={h|y+h • m∈range (X i)}
  have id(v:E3):J (P v)=π v:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  have foot(g):π (X i (b g 0))=y:=by
    rw [←id]
    apply congrArg J
    simpa only [show (0:unitInterval).val=(0:ℝ) from rfl,mul_zero,add_zero] using ((body g).1 0).2.2.1
  have loc(g):X i (b g 0)=y+lo g • m:=by
    rw [←foot g]
    change _=_-_+_
    abel
  have inject:Injective (X i):=fun p q h=>s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective ((smul_right_injective E3 (D.marks.positive i).ne') h))
  have one:Injective lo:=by
    intro g h same
    by_contra diff
    have eq:b g 0=b h 0:=inject (by rw [loc g,loc h,same])
    exact Set.disjoint_left.mp (dis diff) (mem_range_self 0) ⟨0,eq.symm⟩
  have rank(g):let A:={u:ℝ|u∈Ioo (lo g) (hi g) ∧ u∈F}
    A.Finite ∧ Nat.card A≤k:=by
    intro T
    have eq:E i (b g 0) (b g 1)=T:=by
      change {h:ℝ|h∈Ioo (lo g) (hi g) ∧ π (X i (b g 0))+h • m∈range (X i)}=T
      rw [foot]
      rfl
    exact ⟨eq ▸ (body g).2.2.1,eq ▸ (body g).2.2.2.1.le⟩
  obtain ⟨f,sep⟩:=a_finite_family_of_returns_with_a_common_bound_on_true_open_fiber_cardinalities_contains_many_strictly_separated_closed_return_bands lo hi one F (fun g=>⟨b g 0,loc g⟩) (fun g=>(body g).2.1) rank
  refine ⟨b ∘ f,fun g h diff=>dis (fun eq=>diff (f.injective eq)),sep,fun g=>body (f g)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_ideal_window_carries_arbitrarily_many_full_round_original_turns_with_strictly_disjoint_closed_return_bands_and_the_same_exact_rank
