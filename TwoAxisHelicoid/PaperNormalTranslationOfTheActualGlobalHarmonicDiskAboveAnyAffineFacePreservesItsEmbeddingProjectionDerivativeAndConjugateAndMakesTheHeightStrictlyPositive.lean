import TwoAxisHelicoid.PaperEveryOpenConjugateWindowOfEveryNoncentralAffineGapLeafOfAnUnmarkedBlowdownContainsAnIntervalRevisitedByOneGenuineCoherentOrbitOnEachPrescribedEnclosingRegularCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Translate only spatial coordinates. The global complex function, the
embedding's source, and the derivative defining the first fundamental form
are retained in this exact change of coordinates. -/
theorem translating_a_genuine_embedded_harmonic_disk_by_its_affine_face_offset_preserves_projection_and_conjugate_and_realizes_its_positive_height_excess
    {n:E3}(un:‖n‖=1)(c:ℝ)(Λ:Set E3)(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)
    (emb:Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)))
    (ran:range (fun v:complexUnitDisk=>Z (v:ℂ))=Λ)
    (geo:∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v))
    (rep:∀v∈complexUnitDisk,(F v).re=inner ℝ n (Z v)-c ∧ (F v).im=φ (Z v))
    (cont:ContinuousOn φ Λ)(side:∀y∈Λ,c < inner ℝ n y):
    let T:=fun y:E3=>y-c • n
    let Λ':=T '' Λ
    let W:=T ∘ Z
    let ψ:=fun y:E3=>φ (y+c • n)
    let P:=concentrationPlaneProjection un
    (∀p:E3,P (T p)=P p ∧ inner ℝ n (T p)=inner ℝ n p-c) ∧
    Topology.IsEmbedding (fun v:complexUnitDisk=>W (v:ℂ)) ∧ range (fun v:complexUnitDisk=>W (v:ℂ))=Λ' ∧
    (∀v∈complexUnitDisk,fderiv ℝ W v=fderiv ℝ Z v ∧ HarmonicAt W v ∧ (inner ℝ (fderiv ℝ W v 1) (fderiv ℝ W v I)=0 ∧ ‖fderiv ℝ W v 1‖=‖fderiv ℝ W v I‖) ∧ Injective (fderiv ℝ W v)) ∧
    (∀v∈complexUnitDisk,(F v).re=inner ℝ n (W v) ∧ (F v).im=ψ (W v)) ∧
    ContinuousOn ψ Λ' ∧ (∀y∈Λ',0 < inner ℝ n y):=by
  intro T Λ' W ψ P
  have physical(p:E3):P (T p)=P p ∧ inner ℝ n (T p)=inner ℝ n p-c:=by
    constructor
    · change concentrationPlaneProjection un (p-c • n)=_
      rw [map_sub,map_smul,(concentrationPlaneProjection_properties un).2.1,smul_zero,sub_zero]
    · change inner ℝ n (p-c • n)=_
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,un]
      ring
  refine ⟨physical,?_,?_,?_,?_,?_,?_⟩
  · have same:(fun v:complexUnitDisk=>W (v:ℂ))=(Homeomorph.addRight (-(c • n))) ∘ (fun v:complexUnitDisk=>Z (v:ℂ)):=by
      funext v;exact sub_eq_add_neg _ _
    rw [same]
    exact (Homeomorph.addRight (-(c • n))).isEmbedding.comp emb
  · change range (T ∘ (fun v:complexUnitDisk=>Z (v:ℂ)))=T '' Λ
    rw [range_comp,ran]
  · intro z hz
    have harm:HarmonicAt W z:=(geo z hz).1.sub (harmonicAt_const (c • n))
    have deriv:fderiv ℝ W z=fderiv ℝ Z z:=((geo z hz).1.1.differentiableAt (by norm_num)).hasFDerivAt.sub_const _ |>.fderiv
    exact ⟨deriv,harm,deriv ▸ (geo z hz).2⟩
  · intro z hz
    refine ⟨(rep z hz).1.trans (physical (Z z)).2.symm,?_⟩
    simpa only [W,Function.comp_apply,T,ψ,sub_add_cancel] using (rep z hz).2
  · apply cont.comp ((continuous_id.add_const (c • n)).continuousOn)
    rintro _ ⟨y,hy,rfl⟩
    simpa only [T,id_eq,sub_add_cancel] using hy
  · rintro _ ⟨y,hy,rfl⟩
    rw [(physical y).2]
    exact sub_pos.mpr (side y hy)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.translating_a_genuine_embedded_harmonic_disk_by_its_affine_face_offset_preserves_projection_and_conjugate_and_realizes_its_positive_height_excess
