import TwoAxisHelicoid.PaperFiniteHalfplaneConjugateWindowsReturnToTrueRegularCompactAnnuli
import TwoAxisHelicoid.PaperCompactRingWindowsForceDenseRegularFiniteJointMaterialContacts
import TwoAxisHelicoid.PaperOneReflectedPhysicalDiskRealizesFullStripAndAllProperSubstrips
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ComplexConjugate

/-- The actual raw disk in an unbounded true axial gap has dense finite
joint conjugate contacts on the entire conjugate line of its finite face,
at regular material points strictly off the exceptional axis. -/
theorem raw_one_sided_axial_gap_forces_dense_joint_regular_face_contacts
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
    {t c τ:ℝ}(gap:t • m∉S)(sgn:τ=1 ∨ τ= -1)
    (halfline:connectedComponentIn {q:ℝ|q • m∉S} t={q:ℝ|0<τ*(q-c)}):
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t {q:ℝ|0<τ*(q-c)}) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ ∀v:ℝ,∀d>0,∃u:ℝ,|u-v|<d ∧ ∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧ q∉S ∧
        (q,(⟨c,u⟩:ℂ))∈closure ((fun z=>(h.W (h.forward z),H z)) '' complexUnitDisk):=by
  have disk:=raw_real_axis_gap_is_an_exact_schwarz_diameter s horizontal vertical finer shrinks A blowup regular hits outside
    hs normal hS no axis fp conf gap
  rw [halfline] at disk
  obtain ⟨h⟩:=disk
  obtain ⟨H,an,dat,h0,_,_⟩:=h.exists_real_symmetric_holomorphic_height axis fp.1
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let D:=A.leaf (t • m)
  obtain ⟨xr,_,_,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  have all:=raw_actual_axial_leaf_physical_height_image_is_exact_gap s horizontal vertical finer shrinks A blowup regular hits outside
    nc un orth axis fp conf gap
  rw [halfline] at all
  have above(z:ℂ)(hz:z∈complexUnitDisk):0<τ*((H z).re-c):=by
    rw [(dat z hz).1]
    change inner ℝ (h.W (h.forward z)) m∈{q:ℝ|0<τ*(q-c)}
    have zd:h.W (h.forward z)∈D:=(h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
    exact all.subset (mem_image_of_mem _ zd)
  have closedIn(y:E3)(cl:y∈closure D)(middle:0<τ*(inner ℝ y m-c)):y∈D:=by
    have off:inner ℝ y m • m∉S:=connectedComponentIn_subset _ _ (halfline.symm.subset (show inner ℝ y m∈{q:ℝ|0<τ*(q-c)} from middle))
    have yl:y∈L:=A.closedL.closure_subset_iff.mpr (fun z zd=>(A.leaf_subset_regular xr zd).1) cl
    obtain ⟨yr,single⟩:=(raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer shrinks A
      blowup regular hits outside nc un orth axis fp conf).1 y ⟨yl,off⟩
    exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr cl yr (fun mass=>
      single (A.concentration_regular_implies_double_sheets nc un orth finer regular hits ⟨yl,yr⟩ mass))
  refine ⟨h,H,an,dat,h0,?_⟩
  intro v d dp
  have ht:=fun z hz=>(dat z hz).1
  have returns:=fun (v:ℝ) (d:ℝ) (dp:0<d)=>h.each_halfplane_face_window_revisits_a_compact_regular_annulus axis fp.1 sgn an ht above closedIn v dp
  obtain ⟨u,near,q,off,level,cl⟩:=compact_annular_windows_force_dense_joint_regular_plane_contacts ht returns v d dp
  refine ⟨u,near,q,off,level,?_,cl⟩
  exact fun sing=>off ((conf q sing).1.trans (congrArg (fun x:ℝ=>x • m) level))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_one_sided_axial_gap_forces_dense_joint_regular_face_contacts
