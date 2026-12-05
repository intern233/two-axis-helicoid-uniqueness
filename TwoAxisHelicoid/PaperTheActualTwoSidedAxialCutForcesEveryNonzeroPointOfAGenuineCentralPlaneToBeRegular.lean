import TwoAxisHelicoid.PaperTheTwoSidesOfEachGenuineAxialCutAtInfinityAreExchangedByTheTrueThirdHalfTurn
import TwoAxisHelicoid.PaperBothOriginalEndSidesAreActuallySampledAtEveryNonzeroMaterialLimitFixedByTheirExchangingSpatialSymmetry
import TwoAxisHelicoid.PaperDistinctLimitsOfALocallyConstantMaterialEndLabelExcludeCurvatureBlowupAwayFromItsPhysicalCut
import TwoAxisHelicoid.PaperTailComponentLabelsPropagateThroughoutTheClosureOfAnyBlowdownLeafAvoidingTheirPhysicalAxis
import TwoAxisHelicoid.PaperSingleFlatLeafPlaneExtension
import TwoAxisHelicoid.PaperAxialSingularConfinementFromRegularCentralPlane
import TwoAxisHelicoid.PaperClosedAffinePlaneMeetsTrueAxisAboveBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- In any original two-axis blowdown, a genuine central flat plane
normal to a contained line is completely regular except at the origin.
The two real material sides of that line are interchanged over the third
axis and propagate on the whole plane. A genuine curvature core off the
line cannot contain both. -/
theorem the_genuine_two_sided_end_cut_along_a_contained_axis_excludes_every_nonzero_singularity_on_its_central_flat_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(axis:m=e1 ∨ m=e3)(flat:IsFlatBlowdownPlane A m 0):
    ∀z∈S,inner ℝ z m=0→z=0:=by
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜs.image:=emb.toHomeomorph
  have jp(p:s.carrier):(j p:E3)=X p:=rfl
  have ax:x1Axis⊆s.image:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨p,eq⟩:=horizontal t
    exact ⟨p,congrArg coordinateToEuclidean eq⟩
  have az:x3Axis⊆s.image:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨p,eq⟩:=vertical t
    exact ⟨p,congrArg coordinateToEuclidean eq⟩
  let C:=range (fun t:ℝ=>t • m)
  have val(t:ℝ):inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1];ring
  have char(z:E3):z∈C ↔ z=inner ℝ z m • m:=by
    constructor
    · rintro ⟨t,rfl⟩;rw [val]
    · intro eq;exact ⟨_,eq.symm⟩
  have closed:IsClosed C:=by
    rw [show C={z:E3|z=inner ℝ z m • m} by ext z;exact char z]
    exact isClosed_eq continuous_id (by fun_prop)
  have orig:(0:E3)∈C:=⟨0,zero_smul _ _⟩
  have scaled:∀ p ∈ C, ∀ t : ℝ, 0 < t → t • p ∈ C:=by
    rintro _ ⟨r,rfl⟩ t _
    exact ⟨t*r,(smul_smul _ _ _).symm⟩
  have line:C=x1Axis ∨ C=x3Axis:=by
    rcases axis with rfl|rfl
    · left
      apply congrArg Set.range
      funext t;apply PiLp.ext;intro k;fin_cases k <;> simp [e1,coordinateToEuclidean]
    · right
      apply congrArg Set.range
      funext t;apply PiLp.ext;intro k;fin_cases k <;> simp [e3,coordinateToEuclidean]
  obtain ⟨J,tag,K,ck,act,signs,law⟩:=the_two_sides_of_either_original_straight_axis_at_the_puncture_are_exchanged_by_the_actual_third_half_turn ⟨s,rfl⟩ normal hT ax az line
  let label:=tag ∘ j
  have ck':IsCompact (j ⁻¹' K):=j.isCompact_preimage.mpr ck
  have constant(p:s.carrier)(out:p∉j ⁻¹' K)(miss:X p∉C):label=ᶠ[𝓝 p] fun _=>label p:=
    j.continuous.continuousAt.tendsto.eventually (law (j p) out (jp p ▸ miss)).1
  let x:=coordinateToEuclidean ![(0:ℝ),1,0]
  have nz:x≠0:=by intro zero;have h:=congrArg (fun q:E3=>q 1) zero;norm_num [x,coordinateToEuclidean] at h
  have h0:inner ℝ x m=0:=by
    rcases axis with rfl|rfl <;> rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] <;> simp [x,e1,e3,coordinateToEuclidean,dotProduct,Fin.sum_univ_three]
  have off:x∉C:=fun h=>nz (by simpa only [h0,zero_smul] using (char x).mp h)
  have fixed:halfTurnY_E3 x=x:=by
    rw [show x=coordinateToEuclidean ![(0:ℝ),1,0] from rfl,halfTurnY_E3_coord]
    apply congrArg coordinateToEuclidean;funext k;fin_cases k <;> simp [halfTurnY]
  have xr:x∈L\S:=⟨flat.2.1 h0,paper_blowdown_third_axis_regular s horizontal vertical A.positive shrinks blowup 1 one_ne_zero⟩
  have orgS:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have count:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a shrinks finer A blowup regular hits outside flat
  have leaf:A.leaf x={w:E3|inner ℝ w m=0}\S:=by
    have cs:(S∩{w:E3|inner ℝ w m=inner ℝ x m}).Countable:=by rwa [h0]
    have eq:=raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside xr flat.1 (flat.2.2.2 x xr h0) (isPathConnected_plane_sdiff_of_countable_slice flat.1 cs).isConnected.isPreconnected
    rwa [h0] at eq
  have avoid:Disjoint (A.leaf x) C:=by
    apply Set.disjoint_left.mpr
    intro w hw cw
    rw [leaf] at hw
    have eq:w=0:=by simpa only [show inner ℝ w m=0 from hw.1,zero_smul] using (char w).mp cw
    exact hw.2 (eq ▸ orgS)
  have dim:dimH S≤1:=(raw_blowdown_singular_projection_cover s a shrinks finer A blowup regular hits outside).1
  have reach:{w:E3|inner ℝ w m=0}⊆closure (A.leaf x):=by
    rw [leaf]
    simpa only [real_inner_comm m] using physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set dim flat.1 0
  obtain ⟨q,qc⟩:=local_set_hits_have_full_converging_selection (fun i (p:s.carrier)=>a i • X p) (hits x xr.1)
  have twin:=both_sides_of_a_cut_are_sampled_at_every_actual_nonzero_spatial_limit_fixed_by_the_side_exchanging_rotation closed orig scaled J act tag signs ck
    (fun p out miss=>(law p out miss).2) A.positive (shrinks.mono_left finer) off fixed (j ∘ q) (qc.mono_left finer)
  have unlift(p:s.image):X (j.symm p)=(p:E3):=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
  intro z sz height
  by_contra nonzero
  have refuses:z∉C:=fun mem=>nonzero (by simpa only [height,zero_smul] using (char z).mp mem)
  have all(u:ℝ)(sign:u=1 ∨ u= -1):∃p:ℕ→s.carrier,Tendsto (fun i=>a i • X (p i)) (l:Filter ℕ) (𝓝 z) ∧ Tendsto (fun i=>label (p i)) (l:Filter ℕ) (𝓝 u):=by
    obtain ⟨p,cv,seed⟩:=twin u sign
    apply a_locally_constant_material_end_label_propagates_along_each_genuine_blowdown_leaf_missing_its_spatial_cut s finer shrinks A regular hits outside closed orig scaled ck' label constant xr avoid u _ z (reach height)
    refine ⟨fun i=>j.symm (p i),cv.congr (fun i=>congrArg (fun v:E3=>a i • v) (unlift (p i)).symm),?_⟩
    simpa only [label,Function.comp_apply,j.apply_symm_apply] using seed
  obtain ⟨p,pc,hp⟩:=all 1 (Or.inl rfl)
  obtain ⟨w,wc,hw⟩:=all (-1) (Or.inr rfl)
  have impossible:=two_labels_of_actual_material_samples_at_one_curvature_blowup_off_their_closed_physical_cut_agree s A.positive shrinks finer closed orig scaled ck' label constant refuses (blowup z sz) p w pc wc 1 (-1) hp hw
  norm_num at impossible
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_genuine_two_sided_end_cut_along_a_contained_axis_excludes_every_nonzero_singularity_on_its_central_flat_plane
