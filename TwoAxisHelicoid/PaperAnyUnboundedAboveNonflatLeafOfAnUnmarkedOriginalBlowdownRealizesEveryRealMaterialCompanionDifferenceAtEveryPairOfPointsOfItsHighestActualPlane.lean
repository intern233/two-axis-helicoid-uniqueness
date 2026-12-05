import TwoAxisHelicoid.PaperAnyNonflatLeafUnboundedAboveOfAnUnmarkedOriginalBlowdownLiesAboveAGreatestGenuineFlatPlaneAndHasRegularContactsAtDenseFiniteConjugateValues
import TwoAxisHelicoid.PaperEveryRealOriginalCompanionHeightDifferenceIsAttainedAtAnyTwoPrescribedSpatialPointsOnEitherPairOfFacesOfAnUnmarkedBoundedGap
import TwoAxisHelicoid.PaperEveryUnmarkedMinimalPuncturedTorusHasAGenuinelyCurvedMaterialPointAndTheOriginIsSingularOnEveryShrinkingBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A nonflat one-sided leaf with unbounded height forces every
unreferenced original end-companion difference at every ordered pair
of prescribed spatial points of its finite face, even at the collapsed core. -/
theorem every_original_companion_difference_is_attained_at_every_prescribed_pair_of_spatial_points_on_the_finite_face_of_an_unbounded_above_nonflat_leaf
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (unbounded:∀T:ℝ,∃z∈A.leaf y,T< inner ℝ z n)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    ∃c:ℝ,0≤c ∧ c< inner ℝ y n ∧ IsFlatBlowdownPlane A n c ∧ (∀d:ℝ,IsFlatBlowdownPlane A n d → d≤c) ∧
      ∀x:E3,inner ℝ x n=c → ∀z:E3,inner ℝ z n=c → ∀t:ℝ,
        ∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x) ∧
          Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 z) ∧
          Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) n) (l:Filter ℕ) (𝓝 t):=by
  obtain ⟨c,cp,cy,fc,top,pos,j,Z,H,ag,geo,an,hgt,_,contacts⟩:=any_nonflat_actual_leaf_unbounded_above_has_a_highest_genuine_plane_and_dense_finite_joint_contacts_at_regular_points_of_that_plane s finer sh A blow regular hits outside central yr gap unbounded
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have single:=(every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s finer sh A blow regular hits outside N nc unit orth central yr gap).1
  let D:=A.leaf y
  have same:D\{0}=D:=by
    ext z
    refine ⟨fun h=>h.1,fun h=>⟨h,?_⟩⟩
    rintro rfl
    exact (pos 0 h).not_ge (by simpa only [inner_zero_left] using cp)
  have traces:=A.single_leaf_actual_conormal_and_all_prescribed_original_companion_traces finer regular hits outside yr N nc unit orth single sh K Y R ck rc ru ro companion
  change ∃G:PhysicalLeafConormalData (D\{0}),OriginalEndCompanionTrace s a l Y (D\{0}) G.primitive at traces
  rw [same] at traces
  obtain ⟨G,tr⟩:=traces
  have maps(z:ℂ)(zd:z∈complexUnitDisk):Z z∈D:=(ag ⟨z,zd⟩) ▸ (j ⟨z,zd⟩).property
  have material(x:E3)(xd:x∈D):∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x):=by
    obtain ⟨p,cv⟩:=local_set_hits_have_full_converging_selection _ (hits x (A.leaf_subset_regular yr xd).1)
    exact ⟨p,cv.mono_left finer⟩
  obtain ⟨σ,sign,pairs⟩:=each_pair_of_finite_joint_disk_contacts_is_realized_by_the_same_filter_original_end_companion_differences
    finer Y maps geo G tr material an hgt
  have dense(T d:ℝ)(dp:0<d):∃t:ℝ,|t-T|<d ∧ ∃q∈L \ S,∃r∈L \ S,inner ℝ q n=c ∧ inner ℝ r n=c ∧
      ∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q) ∧
        Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 r) ∧
        Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) n) (l:Filter ℕ) (𝓝 t):=by
    obtain ⟨t₁,h₁,q,qr,qc,cq⟩:=contacts (σ*T) (d/2) (half_pos dp)
    obtain ⟨t₂,h₂,r,rr,re,cr⟩:=contacts 0 (d/2) (half_pos dp)
    obtain ⟨p,b,lq,lr,diff⟩:=pairs _ _ cq _ _ cr
    refine ⟨σ*(t₁-t₂),?_,q,qr,r,rr,qc,re,p,b,lq,lr,diff⟩
    rcases sign with rfl|rfl
    · simp only [one_mul] at h₁ ⊢
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2],by linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1]⟩
    · simp only [neg_one_mul] at h₁ ⊢
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1],by linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]⟩
  have origin:=the_origin_is_a_curvature_singularity_of_every_actual_shrinking_blowdown_of_every_unmarked_original_minimal_punctured_torus s A.positive sh regular
  let X:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  let V:=fun j (p:s.carrier)=>inner ℝ n (a j • coordinateToEuclidean (Y p))
  have obs(j:ℕ)(p b:s.carrier):inner ℝ (a j • coordinateToEuclidean (Y p)-a j • coordinateToEuclidean (Y b)) n=V j p-V j b:=by
    rw [inner_sub_left]
    exact congrArg₂ (fun x y:ℝ=>x-y) (real_inner_comm n _) (real_inner_comm n _)
  have move(c:ℝ)(flat:IsFlatBlowdownPlane A n c)(q:E3)(qr:q∈L \ S)(qc:inner ℝ q n=c)(x:E3)(xc:inner ℝ x n=c)
      (b:ℕ→s.carrier)(t:ℝ)(p:ℕ→s.carrier)(cp:Tendsto (fun j=>X j (p j)) (l:Filter ℕ) (𝓝 q))
      (cv:Tendsto (fun j=>V j (p j)-V j (b j)) (l:Filter ℕ) (𝓝 t)):
      ∃w:ℕ→s.carrier,Tendsto (fun j=>X j (w j)) (l:Filter ℕ) (𝓝 x) ∧
        Tendsto (fun j=>V j (w j)-V j (b j)) (l:Filter ℕ) (𝓝 t):=by
    obtain ⟨leaf,cl⟩:=every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s finer sh A blow regular hits outside flat qr qc
    exact original_moving_conjugate_heights_propagate_on_a_regular_flat_leaf_away_from_the_core s finer (sh.mono_left finer) A regular hits outside ck Y R ru ro companion origin flat qr
      (fun w hw=>(leaf ▸ hw : w∈{z:E3|inner ℝ z n=c}\S).1) (fun i=>V i (b i)) t ⟨p,cp,cv⟩ x (cl ▸ xc)
  refine ⟨c,cp,cy,fc,top,?_⟩
  intro x fx z fz t
  let G:=fun j (b:s.carrier × s.carrier)=>(X j b.1,X j b.2,V j b.1-V j b.2)
  obtain ⟨seeds,_⟩:=local_set_hits_have_full_converging_selection _ (hits y yr.1)
  let _:Nonempty s.carrier:=⟨seeds 0⟩
  let C:Set (E3 × E3 × ℝ):={x|∃b:ℕ→s.carrier × s.carrier,Tendsto (fun j=>G j (b j)) (l:Filter ℕ) (𝓝 x)}
  have closed:IsClosed ((fun r:ℝ=>(x,z,r)) ⁻¹' C):=(all_same_filter_material_selection_limits_are_closed l finer G).preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have all:t∈closure ((fun r:ℝ=>(x,z,r)) ⁻¹' C):=by
    apply Metric.mem_closure_iff.mpr
    intro d dp
    obtain ⟨b,bt,q,qr,r,rr,qx,rz,p,p',cp,cp',cv⟩:=dense t d dp
    have hd:Tendsto (fun j=>V j (p j)-V j (p' j)) (l:Filter ℕ) (𝓝 b):=by simpa only [obs] using cv
    obtain ⟨f,hf,vf⟩:=move _ fc q qr qx x fx p' b p cp hd
    have rev:Tendsto (fun j=>V j (p' j)-V j (f j)) (l:Filter ℕ) (𝓝 (-b)):=by simpa only [neg_sub] using vf.neg
    obtain ⟨g,hg,vg⟩:=move _ fc r rr rz z fz f (-b) p' cp' rev
    have back:Tendsto (fun j=>V j (f j)-V j (g j)) (l:Filter ℕ) (𝓝 b):=by simpa only [neg_sub,neg_neg] using vg.neg
    refine ⟨b,⟨fun j=>(f j,g j),hf.prodMk_nhds (hg.prodMk_nhds back)⟩,?_⟩
    simpa only [Real.dist_eq,abs_sub_comm] using bt
  obtain ⟨b,hb⟩:=closed.closure_eq ▸ all
  obtain ⟨hf,hg⟩:=(Prod.tendsto_iff _ _).mp hb
  obtain ⟨hx,hd⟩:=(Prod.tendsto_iff _ _).mp hg
  refine ⟨fun j=>(b j).1,fun j=>(b j).2,hf,hx,?_⟩
  simpa only [obs] using hd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_companion_difference_is_attained_at_every_prescribed_pair_of_spatial_points_on_the_finite_face_of_an_unbounded_above_nonflat_leaf
