import TwoAxisHelicoid.PaperARealLinearAxialCompanionBoundForcesTheEntireRawFoliation
import TwoAxisHelicoid.PaperAllTrueFiniteAndInfiniteAxialGapsGiveUnboundedPhysicalConjugateSpreadAtTheirFiniteFaces

noncomputable section
namespace TwoAxisHelicoid.Paper.TrueCentralAxis

open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem original_companion_spread_bounds_on_nonzero_planes_force_a_connected_singular_axis    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (bounds:∀c:ℝ,c≠0→c • m∈S→OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m c):
    OrdConnected {t:ℝ|t • m∈S} ∧ IsConnected S:=by
  let J:Set ℝ:={t|t • m∈S}
  obtain ⟨closed,org,spatial,_⟩:=raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A
    blowup regular hits outside axis fp conf
  have interval:OrdConnected J:=by
    constructor
    intro x hx y hy t middle
    by_contra missing
    have xt:x<t:=lt_of_le_of_ne middle.1 (fun eq=>missing (eq ▸ hx))
    have ty:t<y:=lt_of_le_of_ne middle.2 (fun eq=>missing (eq ▸ hy))
    obtain ⟨lo,hi,fin,loS,hiS,_,_,tinside⟩:=real_height_between_closed_obstructions_has_finite_gap (K:=J) closed hx hy xt ty missing
    have endpt:∃c:ℝ,c≠0 ∧ c∈J ∧ (c=lo ∨ c=hi):=by
      by_cases nz:lo=0
      · exact ⟨hi,fun eq=>by linarith [tinside.1,tinside.2],hiS,Or.inr rfl⟩
      · exact ⟨lo,nz,loS,Or.inl rfl⟩
    obtain ⟨c,nz,cS,face⟩:=endpt
    obtain ⟨T,bound⟩:=bounds c nz cS
    obtain ⟨u,large,q,z,qa,za,qc,zc,qr,zr,p,w,pq,wz,cv⟩:=
      raw_finite_gap_forces_unbounded_unreferenced_pairwise_original_companion_differences s horizontal vertical
        finer shrinks A blowup regular hits outside hs normal hS axis fp conf missing fin K Y R ck rc ru ro companion c face T
    exact (not_le_of_gt large) (bound q z qa za qc zc qr zr p w pq wz u cv)
  refine ⟨interval,?_⟩
  rw [spatial]
  have conn:IsConnected J:=⟨⟨0,org⟩,interval.isPreconnected⟩
  exact conn.image _ (continuous_id.smul continuous_const).continuousOn

open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem original_companion_spread_bounds_force_the_origin_or_the_entire_true_singular_axis    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (bounds:∀c:ℝ,c≠0→c • m∈S→OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m c):
    S={0} ∨ S=range (fun t:ℝ=>t • m):=by
  let J:Set ℝ:={q|q • m∈S}
  obtain ⟨interval,_⟩:=original_companion_spread_bounds_on_nonzero_planes_force_a_connected_singular_axis s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS axis fp conf K Y R ck rc ru ro companion bounds
  obtain ⟨closed,org,spatial,_⟩:=raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A blowup regular hits outside axis fp conf
  have rotates:halfTurnY_E3 m= -m:=by
    rcases axis with rfl|rfl <;> apply PiLp.ext <;> intro j <;> fin_cases j <;> simp [halfTurnY_E3,halfTurnY,e1,e3,coordinateToEuclidean]
  have sym(q:ℝ):-q∈J↔q∈J:=by
    obtain ⟨_,_,_,_,_,_,_,ys⟩:=paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
    have :=ys (q • m)
    rw [map_smul,rotates,smul_neg,←neg_smul] at this
    exact this
  rcases real_closed_symmetric_interval_has_a_positive_terminal_face_or_is_trivial (J:=J) closed org interval sym with only|all|gap
  · left
    change S=(fun t:ℝ=>t • m) '' J at spatial
    simpa only [only,image_singleton,zero_smul] using spatial
  · right
    change S=(fun t:ℝ=>t • m) '' J at spatial
    simpa only [all,image_univ] using spatial
  · obtain ⟨c,t,cp,cj,tj,half⟩:=gap
    obtain ⟨T,bounded⟩:=bounds c cp.ne' cj
    have half':connectedComponentIn {q:ℝ|q • m∉S} t={q:ℝ|0<(1:ℝ)*(q-c)}:=by
      change connectedComponentIn Jᶜ t=_
      rw [half]
      ext x
      simp only [mem_Ioi,mem_ofPred_eq,one_mul,sub_pos]
    obtain ⟨u,big,q,z,qa,za,ql,zl,qr,zr,p,w,cq,cz,cv⟩:=
      raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face s horizontal vertical finer shrinks A
        blowup regular hits outside hs normal hS axis fp conf tj (Or.inl rfl) half' K Y R ck rc ru ro companion T
    exact False.elim ((not_le_of_gt big) (bounded q z qa za ql zl qr zr p w cq cz u cv))

open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem every_true_axial_singular_set_is_the_origin_or_the_whole_line    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    : S={0} ∨ S=range (fun t:ℝ=>t • m):=by
  obtain ⟨K,Y,R,ck,rc,ru,ro,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  apply original_companion_spread_bounds_force_the_origin_or_the_entire_true_singular_axis s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS axis fp conf K Y R ck rc ru ro law
  intro c nz mark
  exact every_nonzero_singular_axial_level_has_zero_original_companion_spread s horizontal vertical finer shrinks
    A blowup regular hits outside hs normal axis conf K Y R ck ru ro law nz mark

open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem bounded_central_plane_companion_spread_alone_forces_the_entire_singular_axis    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (center:OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m 0):
    S=range (fun t:ℝ=>t • m):=by
  rcases every_true_axial_singular_set_is_the_origin_or_the_whole_line s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS axis fp conf with origin|all
  · have mn:m≠0:=fun eq=>by simpa only [eq,norm_zero,zero_ne_one] using fp.1
    let G:Set ℝ:={q|q • m∉S}
    have gc(q:ℝ):q∈G↔q≠0:=by simp only [G,mem_ofPred_eq,origin,mem_singleton_iff,smul_eq_zero,mn,or_false]
    have g1:(1:ℝ)∈G:=(gc 1).mpr one_ne_zero
    have go:(0:ℝ)∉G:=fun hz=>(gc 0).mp hz rfl
    have positive:Ioi (0:ℝ)⊆G:=fun x xp=>(gc x).mpr xp.ne'
    have half:connectedComponentIn G 1=Ioi 0:=by
      ext x;constructor
      · intro xx
        by_contra bad
        have non:x≤0:=le_of_not_gt bad
        have pre:IsPreconnected (connectedComponentIn G 1):=isPreconnected_connectedComponentIn
        exact go (connectedComponentIn_subset G 1 (pre.Icc_subset xx (mem_connectedComponentIn g1) ⟨non,zero_le_one⟩))
      · exact fun xp=>isPreconnected_Ioi.subset_connectedComponentIn (show (1:ℝ)∈Ioi 0 from (zero_lt_one:(0:ℝ)<1)) positive xp
    have exactHalf:connectedComponentIn G 1={q:ℝ|0<(1:ℝ)*(q-0)}:=by
      rw [half];ext q;simp only [mem_Ioi,mem_ofPred_eq,one_mul,sub_zero]
    obtain ⟨T,bd⟩:=center
    obtain ⟨u,big,q,z,qa,za,ql,zl,qr,zr,p,w,cq,cz,cv⟩:=raw_halfline_gap_forces_unbounded_pairwise_original_conjugates_at_its_finite_face
      s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS axis fp conf g1 (Or.inl rfl) exactHalf K Y R ck rc ru ro companion T
    exact False.elim ((not_le_of_gt big) (bd q z qa za ql zl qr zr p w cq cz u cv))
  · exact all

open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem linear_original_axial_companion_growth_forces_full_flat_raw_support    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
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
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {B:ℝ}(growth:∀p:s.carrier,|inner ℝ m (coordinateToEuclidean (Y p))|≤B*(1+‖coordinateToEuclidean (s.position p)‖)):
    S=range (fun t:ℝ=>t • m) ∧ L=univ ∧
    ∀x:E3,x≠inner ℝ x m • m→x∈L\S ∧ IsFlatBlowdownPlane A m (inner ℝ x m):=by
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  have unique(y:E3)(hy:y∈S)(zero:inner ℝ y m=0):y=0:=by simpa only [zero,zero_smul] using (conf y hy).1
  have central:=@linear_original_axial_companion_growth_annihilates_every_central_plane_sample s a l finer (shrinks.mono_left finer) S L A
    regular hits outside K ck Y R ru ro companion m fp org unique B growth
  have bd:OriginalAxialCompanionSpreadBoundedOnPlane s a l Y S m 0:=by
    refine ⟨0,?_⟩
    intro q z _ _ qh zh _ _ p w cp cw u lim
    have cv:= (central qh p cp).sub (central zh w cw)
    have at0:Tendsto (fun i=>inner ℝ (a i • coordinateToEuclidean (Y (p i))-a i • coordinateToEuclidean (Y (w i))) m) (l:Filter ℕ) (𝓝 0):=by
      simpa only [real_inner_comm m,inner_sub_right,sub_zero] using cv
    exact (tendsto_nhds_unique lim at0).le
  have full:=bounded_central_plane_companion_spread_alone_forces_the_entire_singular_axis s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS axis fp conf K Y R ck rc ru ro companion bd
  have flat(t:ℝ):IsFlatBlowdownPlane A m t:=by
    have mark:t • m∈S:=full ▸ mem_range_self t
    have eq:inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
    simpa only [eq] using (conf _ mark).2
  refine ⟨full,eq_univ_of_forall fun y=>(flat (inner ℝ y m)).2.1 rfl,?_⟩
  intro x off
  exact ⟨⟨(flat _).2.1 rfl,fun bad=>off (conf x bad).1⟩,flat _⟩

end TwoAxisHelicoid.Paper.TrueCentralAxis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.original_companion_spread_bounds_on_nonzero_planes_force_a_connected_singular_axis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.original_companion_spread_bounds_force_the_origin_or_the_entire_true_singular_axis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.every_true_axial_singular_set_is_the_origin_or_the_whole_line
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.bounded_central_plane_companion_spread_alone_forces_the_entire_singular_axis
#print axioms TwoAxisHelicoid.Paper.TrueCentralAxis.linear_original_axial_companion_growth_forces_full_flat_raw_support
