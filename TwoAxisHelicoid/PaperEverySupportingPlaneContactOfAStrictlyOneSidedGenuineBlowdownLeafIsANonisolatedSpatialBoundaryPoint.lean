import TwoAxisHelicoid.PaperTheBoundaryOfAStrictlyOneSidedMinimalSurfaceCannotHaveAnIsolatedContactAtTheOrigin
import TwoAxisHelicoid.PaperPuncturedProperHalfspaceLeaf

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every contact of an actual leaf with a strict supporting plane is
approached by additional ambient boundary points of that very same leaf. -/
theorem BlowdownRegularAtlas.strictly_one_sided_leaf_contacts_have_other_spatial_boundary_points_arbitrarily_near
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    {n p:E3} (unit:‖n‖=1) (pos:∀y∈A.leaf x,inner ℝ p n < inner ℝ y n)
    (contact:p∈closure (A.leaf x)) :
    ∀R>0,∃y∈closure (A.leaf x),y≠p ∧ dist y p<R ∧ y∉A.leaf x := by
  obtain ⟨O,turn⟩ := exists_isometry_with_prescribed_third_coordinate n unit
  let T := (Homeomorph.subRight p).trans O.toHomeomorph
  have tp : T p=0 := by change O (p-p)=0;simp
  have move (y:E3) : T y=O (y-p) := rfl
  let U := T '' A.leaf x
  have closureEq : T '' closure (A.leaf x)=closure U := T.image_closure _
  have c0 : (0:E3)∈closure U := closureEq ▸ ⟨p,contact,tp⟩
  have upper : ∀y∈U,0<y 2 := by
    rintro _ ⟨v,hv,rfl⟩
    rw [move,turn,inner_sub_left]
    exact sub_pos.mpr (pos v hv)
  have charts : ∀ y∈U, ∃ (Y:ℂ→E3) (z:ℂ),Y z=y ∧ (∀ᶠ w in 𝓝 z,Y w∈U) ∧
      HarmonicAt Y z ∧ (inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 ∧
      ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧ Injective (fderiv ℝ Y z) := by
    rintro _ ⟨v,hv,rfl⟩
    let _:=A.intrinsicLeafTopology reg
    let _:=A.intrinsicLeafChartedSpace reg
    let q : IntrinsicBlowdownLeaf A x := ⟨v,hv⟩
    let e := chartAt ℂ q
    have qs : q∈e.source := mem_chart_source ℂ q
    let X := fun w:ℂ => (e.symm w).position
    have eq : coordinateToEuclidean ∘ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm)=X := by
      funext w
      exact surfaceEuclidean_toCartesian _
    obtain ⟨harm,iso,inj⟩:=physical_geometry_of_harmonic_immersion_chart e
      (A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q)).2 (e.map_source qs)
    rw [eq] at harm iso inj
    let Z := fun w:ℂ=>X w-p
    have hZ : HarmonicAt Z (e q) := harm.sub (harmonicAt_const p)
    have iZ : inner ℝ (fderiv ℝ Z (e q) 1) (fderiv ℝ Z (e q) I)=0 ∧
        ‖fderiv ℝ Z (e q) 1‖=‖fderiv ℝ Z (e q) I‖ := by simpa only [Z,fderiv_sub_const] using iso
    have jZ : Injective (fderiv ℝ Z (e q)) := by simpa only [Z,fderiv_sub_const] using inj
    refine ⟨O ∘ Z,e q,?_,?_,rotated_physical_harmonic_conformal_immersion O hZ iZ jZ⟩
    · change O ((e.symm (e q)).position-p)=O (v-p)
      rw [e.left_inv qs]
    · exact Eventually.of_forall fun w=> ⟨X w,(e.symm w).mem_leaf,rfl⟩
  intro R rp
  obtain ⟨y,hy,ne,small,off⟩ :=
    a_strictly_positive_minimal_surface_cannot_have_an_isolated_spatial_boundary_contact_at_the_origin upper c0 charts R rp
  rw [←closureEq] at hy
  obtain ⟨z,cz,rfl⟩:=hy
  refine ⟨z,cz,fun eq=>ne (eq ▸ tp),?_,fun hz=>off ⟨z,hz,rfl⟩⟩
  rwa [move,O.norm_map,←dist_eq_norm] at small

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.strictly_one_sided_leaf_contacts_have_other_spatial_boundary_points_arbitrarily_near
