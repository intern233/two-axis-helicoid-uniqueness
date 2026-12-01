import TwoAxisHelicoid.PaperHelicoidRulings
import TwoAxisHelicoid.PaperSignedPitchTube

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex
open scoped Topology

/-- Literal Proposition3.10(1), for the original specified lines. -/
theorem paper_proposition_3_10_part1 {M H Z ℓ:Set E3}
    (hM:InClassC M) (data:IsClassCData M H Z ℓ) :
    ∃ x:E3,ℓ∩Z={x} := by
  obtain ⟨U,hZ,hL⟩:=exists_standard_isometry hM data
  refine ⟨U.symm 0,?_⟩
  ext x
  constructor
  · rintro ⟨hl,hz⟩
    have xl:U x∈x1Axis:=hL ▸ mem_image_of_mem U hl
    have xz:U x∈x3Axis:=hZ ▸ mem_image_of_mem U hz
    obtain ⟨r,hr⟩:=xl
    obtain ⟨t,ht⟩:=xz
    have rt:=hr.trans ht.symm
    have rz:r=0:=congrArg (fun y:E3=>y 0) rt
    have zero:U x=0 := by rw [← hr,rz];ext j;fin_cases j <;> simp
    exact mem_singleton_iff.mpr (U.injective (zero.trans (U.apply_symm_apply 0).symm))
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    have zl:(0:E3)∈U '' ℓ:=hL.symm ▸ (show (0:E3)∈x1Axis from ⟨0,by ext j;fin_cases j <;> simp⟩)
    have zz:(0:E3)∈U '' Z:=hZ.symm ▸ (show (0:E3)∈x3Axis from ⟨0,by ext j;fin_cases j <;> simp⟩)
    obtain ⟨a,ha,he⟩:=zl
    obtain ⟨b,hb,hb0⟩:=zz
    exact ⟨by simpa only [← he,U.symm_apply_apply] using ha,
      by simpa only [← hb0,U.symm_apply_apply] using hb⟩

theorem helicoidRuling_zero (p:ℝ) : helicoidRuling p 0=x1Axis := by
  ext x
  simp only [helicoidRuling,x1Axis,mem_range,zero_div]
  constructor <;> rintro ⟨r,rfl⟩ <;> refine ⟨r,?_⟩ <;> simp [helicoidMap]

/-- The specified line is a genuine ruling, in every Euclidean
presentation of the specified helicoid, with its unique height label. -/
theorem paper_proposition_3_10_part2 {M H Z ℓ:Set E3}
    (hM:InClassC M) (data:IsClassCData M H Z ℓ)
    {q:ℝ} (hq:q≠0) (W:E3 ≃ᵢ E3) (presentation:H=W '' helicoidSurface q) :
    (∃! h:ℝ,ℓ=W '' helicoidRuling q h) ∧ ℓ⊆H := by
  obtain ⟨U,hZ,hL⟩:=exists_standard_isometry hM data
  obtain ⟨p,standard,hh⟩:=standard_position hM data U hZ hL
  have hull:H=U.symm '' helicoidSurface p := by
    have eq:=congrArg (fun A:Set E3=>U.symm '' A) hh
    simpa only [image_image,U.symm_apply_apply,image_id'] using eq
  have line:ℓ=U.symm '' helicoidRuling p 0 := by
    rw [helicoidRuling_zero,← hL,image_image]
    simp only [U.symm_apply_apply,image_id']
  have families:=helicoid_rulings_representation_independent standard.2.1 hq U.symm W
    (hull.symm.trans presentation)
  have in_family:ℓ∈range (fun h:ℝ=>W '' helicoidRuling q h) := by
    rw [← families]
    exact ⟨0,line.symm⟩
  obtain ⟨h,he⟩:=in_family
  refine ⟨⟨h,he.symm,?_⟩,?_⟩
  · intro k hk
    exact helicoidRuling_parameter_injective hq (W.injective.image_injective (hk.symm.trans he.symm))
  · rw [← he,presentation]
    exact image_mono (helicoidRuling_sub h)

/-- The literal reflection used for negative pitch in3.10(4). -/
def paperPitchReflectionIsometry : E3 ≃ᵢ E3 where
  toEquiv:=paperPitchReflectionLinear.toEquiv
  isometry_toFun:=paperPitchReflection_isometry

theorem standard_position_pitch_reflection {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) :
    InStandardPosition (paperPitchReflectionIsometry '' M) (-p) := by
  have graph:HasC1GraphEndOverStandard (paperPitchReflectionIsometry '' M) (-p) := by
    apply graphEnd_reparam (q:=p) (σ:=1) (ε:= -1) (s:=1) (γ:=0)
      paperPitchReflectionIsometry (by norm_num) (by norm_num) (by norm_num) (by ring) _ standard.2.2.1
    intro b t
    change paperPitchReflectionLinear (helicoidMap p (1*b.1,-1*b.2+0)+
      t • helicoidNormal p (1*b.1,-1*b.2+0))= _
    simp only [one_mul,neg_one_mul,add_zero,map_add,map_smul,helicoidNormal_pitch_reflection,neg_neg]
    rw [show paperPitchReflectionLinear (helicoidMap p (b.1,-b.2))=
      helicoidMap (-p) b from by
        simpa only [paperPitchReflectionLinear,neg_neg,Prod.mk.eta] using! helicoidMap_pitch_reflection p b.1 (-b.2)]
  refine ⟨classC_isometry _ standard.1,neg_ne_zero.mpr standard.2.1,graph,?_,?_⟩
  · rintro x ⟨t,rfl⟩
    exact ⟨coordinateToEuclidean ![0,0,t],standard.2.2.2.1 ⟨t,rfl⟩,by
      ext j;fin_cases j <;> simp [paperPitchReflectionIsometry,paperPitchReflectionLinear,helicoidPitchReflection]⟩
  · rintro x ⟨t,rfl⟩
    exact ⟨coordinateToEuclidean ![t,0,0],standard.2.2.2.2 ⟨t,rfl⟩,by
      ext j;fin_cases j <;> simp [paperPitchReflectionIsometry,paperPitchReflectionLinear,helicoidPitchReflection]⟩

theorem standard_position_positive_scale {M:Set E3} {p c:ℝ}
    (standard:InStandardPosition M p) (hc:0<c) :
    InStandardPosition ((fun x:E3=>c • x) '' M) (c*p) := by
  exact ⟨classC_smul hc standard.1,mul_ne_zero hc.ne' standard.2.1,
    graphEnd_smul hc standard.2.2.1,
    x3Axis_smul c hc ▸ image_mono standard.2.2.2.1,
    x1Axis_smul c hc ▸ image_mono standard.2.2.2.2⟩

/-- The exact piecewise similarity specified in Proposition3.10(4). -/
def paperPitchNormalizationMap (p:ℝ) (U:E3 ≃ᵢ E3) (x:E3) : E3 :=
  |p|⁻¹ • (if 0<p then U x else helicoidPitchReflection (U x))

theorem paper_proposition_3_10_part4 {M:Set E3} {p:ℝ} (U:E3 ≃ᵢ E3)
    (standard:InStandardPosition (U '' M) p) :
    (∃ V:E3 ≃ᵢ E3,∀ x,paperPitchNormalizationMap p U x=|p|⁻¹ • V x) ∧
      InStandardPosition (paperPitchNormalizationMap p U '' M) 1 := by
  have positive : 0 < |p|⁻¹:=inv_pos.mpr (abs_pos.mpr standard.2.1)
  by_cases hp:0<p
  · have id:paperPitchNormalizationMap p U=(fun x:E3=>|p|⁻¹ • x)∘U := by
      funext x;simp [paperPitchNormalizationMap,hp]
    have h:=standard_position_positive_scale standard positive
    have pitch:|p|⁻¹*p=1 := by rw [abs_of_pos hp,inv_mul_cancel₀ hp.ne']
    rw [pitch,← image_comp] at h
    exact ⟨⟨U,fun x=>by simp [paperPitchNormalizationMap,hp]⟩,id ▸ h⟩
  · have hn:p<0:=lt_of_le_of_ne (le_of_not_gt hp) standard.2.1
    have id:paperPitchNormalizationMap p U=
        (fun x:E3=>|p|⁻¹ • x)∘paperPitchReflectionIsometry∘U := by
      funext x;simp [paperPitchNormalizationMap,hp,paperPitchReflectionIsometry,paperPitchReflectionLinear]
    have h:=standard_position_positive_scale (standard_position_pitch_reflection standard) positive
    have pitch:|p|⁻¹*(-p)=1 := by rw [abs_of_neg hn,inv_mul_cancel₀ (neg_ne_zero.mpr hn.ne)]
    rw [pitch,← image_comp,← image_comp] at h
    refine ⟨⟨U.trans paperPitchReflectionIsometry,fun x=>?_⟩,id ▸ h⟩
    simp [paperPitchNormalizationMap,hp,paperPitchReflectionIsometry,paperPitchReflectionLinear]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_proposition_3_10_part1
#print axioms TwoAxisHelicoid.Paper.paper_proposition_3_10_part2
#print axioms TwoAxisHelicoid.Paper.paper_proposition_3_10_part4
