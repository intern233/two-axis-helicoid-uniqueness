import TwoAxisHelicoid.PaperEveryTrueJointContactIsAnOriginalMaterialConjugateSample
import TwoAxisHelicoid.PaperDenseFiniteComplexHeightContactsAtTrueRegularPlanePoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace 
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- Every finite conjugate window on either face of a bounded axial gap
contains a genuine limiting axial difference of the prescribed original
end companion. Its original samples converge to the same off-axis regular
point for every choice of the comparison seeds approaching the true axis. -/
theorem raw_bounded_gap_forces_dense_original_axial_companion_samples_at_regular_faces
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) :
    ∀c:ℝ,c=lo ∨ c=hi → ∀v:ℝ,∀d>0,∃u:ℝ,|u-v|<d ∧ ∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧ q∉S ∧
    ∀b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 (t • m))→
      ∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q) ∧
        Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) m)
          (l:Filter ℕ) (𝓝 u):=by
  obtain ⟨h,H,an,dat,h0,faces⟩:=raw_bounded_axial_disk_has_dense_finite_joint_contacts_at_regular_points_of_both_faces s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS no axis fp conf gap finite
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨xr,_,single,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  let D:=A.leaf (t • m)
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have same:D\{0}=D:=by
    ext y
    refine ⟨fun hy=>hy.1,fun hy=>⟨hy,?_⟩⟩
    rintro rfl
    exact (A.leaf_subset_regular xr hy).2 org
  have intermediate:=A.single_leaf_actual_conormal_and_all_prescribed_original_companion_traces finer regular hits outside xr _ nc un orth single shrinks K Y R ck rc ru ro companion
  change ∃G:PhysicalLeafConormalData (D\{0}),OriginalEndCompanionTrace s a l Y (D\{0}) G.primitive at intermediate
  have labs:∃G:PhysicalLeafConormalData D,OriginalEndCompanionTrace s a l Y D G.primitive:=by
    rw [←same]
    exact intermediate
  obtain ⟨G',tr⟩:=labs
  have hit(y:E3)(yd:y∈D):∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 y):=by
    obtain ⟨p,cv⟩:=local_set_hits_have_full_converging_selection _ (hits y (A.leaf_subset_regular xr yd).1)
    exact ⟨p,cv.mono_left finer⟩
  obtain ⟨σ,sgn,applyTrace⟩:=h.every_finite_joint_disk_contact_lifts_to_the_original_end finer Y G' tr hit an (fun z hz=>(dat z hz).1) h0
  intro c face v d dp
  obtain ⟨u,close,q,axisoff,lvl,off,cl⟩:=faces c face (σ*v) d dp
  refine ⟨σ*u,?_,q,axisoff,lvl,off,?_⟩
  · rcases sgn with e|e
    · simpa only [e,one_mul] using close
    · simp only [e,neg_one_mul] at close ⊢
      rw [←abs_neg]
      simpa only [neg_sub,sub_neg_eq_add,add_comm] using close
  · intro b cb
    obtain ⟨p,cv,pv⟩:=applyTrace _ _ cl b cb
    refine ⟨p,cv,?_⟩
    rcases sgn with e|e
    · simpa only [e,one_mul] using pv
    · simpa only [e,neg_one_mul,neg_neg] using pv.neg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_bounded_gap_forces_dense_original_axial_companion_samples_at_regular_faces
