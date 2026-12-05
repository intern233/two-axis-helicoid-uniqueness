import TwoAxisHelicoid.PaperEachFiniteConjugateWindowRevisitsACompactRegularPhysicalAnnulus
import TwoAxisHelicoid.PaperCompactRingWindowsForceDenseRegularFiniteJointMaterialContacts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ComplexConjugate

/-- At each finite face of a bounded axial gap, finite conjugate values
realized jointly with regular material points are dense on the whole
conjugate line. The same reflected disk and normalized height work on
both faces and in all windows. -/
theorem raw_bounded_axial_disk_has_dense_finite_joint_contacts_at_regular_points_of_both_faces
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
    {t:ℝ}(gap:t • m∉S) {lo hi:ℝ}(finite:connectedComponentIn {c:ℝ|c • m∉S} t=Ioo lo hi):
    ∃ (h:TrueAxisDiameterParameter (A.leaf (t • m)) m t (Ioo lo hi)) (H:ℂ→ℂ),
      AnalyticOnNhd ℂ H complexUnitDisk ∧ (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ ∀c:ℝ,c=lo ∨ c=hi → ∀v:ℝ,∀d>0,
      ∃v':ℝ,|v'-v|<d ∧ ∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧ q∉S ∧
        (q,(⟨c,v'⟩:ℂ))∈closure ((fun z=>(h.W (h.forward z),H z)) '' complexUnitDisk):=by
  obtain ⟨h,H,an,data,h0,cl,range,esc⟩:=raw_finite_axial_disk_has_simultaneous_true_strip_properness_and_closed_complex_image s horizontal vertical finer shrinks A blowup regular hits outside hs normal hS no axis fp conf gap finite
  refine ⟨h,H,an,data,h0,?_⟩
  intro c face v d dp
  have realPart:=fun z hz=>(data z hz).1
  have ret:=fun (v:ℝ) (d:ℝ) (hd:0<d)=>h.each_finite_conjugate_window_revisits_a_compact_physical_annulus axis fp.1 an realPart range cl esc c v face hd
  obtain ⟨u,ud,q,ne,level,clu⟩:=compact_annular_windows_force_dense_joint_regular_plane_contacts realPart ret v d dp
  refine ⟨u,ud,q,ne,level,?_,clu⟩
  intro sing
  exact ne ((conf q sing).1.trans (congrArg (fun x:ℝ=>x • m) level))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_bounded_axial_disk_has_dense_finite_joint_contacts_at_regular_points_of_both_faces
