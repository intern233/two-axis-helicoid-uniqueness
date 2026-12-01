import TwoAxisHelicoid.PaperImmersionRotation
import TwoAxisHelicoid.HolomorphicCoverPullback

/-! Transport of the actual induced analytic structure by an actual
homeomorphism, and the embedded-surface versions of rotation and homothety. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000

theorem immersionComplexStructure_transport {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {F N : Y → E3} {S : ChartedSpace ℂ Y} (hS : IsImmersionComplexStructure F N S)
    (e : Y ≃ₜ Z) :
    letI := S
    ∃ T : ChartedSpace ℂ Z,IsImmersionComplexStructure (F ∘ e.symm) (N ∘ e.symm) T ∧
      letI := T
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm := by
  let _ := S
  let _ := hS.1
  have hlocal : IsLocalHomeomorph e.symm := e.symm.isLocalHomeomorph
  let T := holomorphicCoverAtlas hlocal
  have him : IsImmersionComplexStructure (F ∘ e.symm) (N ∘ e.symm) T := by
    refine ⟨holomorphicCoverAtlas_isManifold hlocal,?_⟩
    rintro _ ⟨d,c,hd,hc,rfl⟩ w hw
    have point (z : ℂ) (hz : z∈(d.trans c).target) :
        e.symm (d.symm (c.symm z))=c.symm z := by
      rw [congrFun hd _,d.right_inv hz.2]
    obtain ⟨D,hD,h1,ho,hn,a,ha,hor⟩ := hS.2 c hc w hw.1
    refine ⟨D,hD.congr_of_eventuallyEq ?_,h1,ho,hn,a,ha,?_⟩
    · filter_upwards [(d.trans c).open_target.mem_nhds hw] with z hz
      exact congrArg F (point z hz)
    · change cross3 (D 1) (D I)=a • N (e.symm (d.symm (c.symm w)))
      rw [point w hw]
      exact hor
  refine ⟨T,him,?_⟩
  let _ := T
  have hld := holomorphicCoverAtlas_localDiffeomorph hlocal
  let d := hld.diffeomorphOfBijective e.symm.bijective
  have hd : (d.symm : Y → Z)=e := by
    funext y
    apply e.symm.injective
    exact (d.apply_symm_apply y).trans (e.symm_apply_apply y).symm
  exact ⟨hd ▸ d.symm.contMDiff,hld.contMDiff⟩

def paperRotationImageHomeomorph (R : E3 ≃ₗᵢ[ℝ] E3) (M : Set E3) : M ≃ₜ (R '' M) :=
  R.toHomeomorph.image M

def paperScaleImageHomeomorph (c : ℝ) (hc : c≠0) (M : Set E3) :
    M ≃ₜ ((fun x : E3 => c • x) '' M) :=
  (Homeomorph.smulOfNeZero c hc).image M

/-- A rotation, as a map between the two actual subsets, is biholomorphic
for the original and transported induced complex structures. -/
theorem isComplexStructureOf_rotation {M : Set E3} {N : E3 → E3} {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) (R : E3 ≃ₗᵢ[ℝ] E3) (hR : paperRotationDeterminant R=1) :
    letI := S
    ∃ T : ChartedSpace ℂ (R '' M),IsComplexStructureOf (R '' M) (fun x => R (N (R.symm x))) T ∧
      letI := T
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (paperRotationImageHomeomorph R M) ∧
        ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (paperRotationImageHomeomorph R M).symm := by
  let e := paperRotationImageHomeomorph R M
  have hi := (isComplexStructureOf_iff_immersion M N S).mp hS
  have hr := immersionComplexStructure_rotation hi R hR
  obtain ⟨T,hT,hbi⟩ := immersionComplexStructure_transport hr e
  refine ⟨T,?_,hbi⟩
  apply (isComplexStructureOf_iff_immersion _ _ _).mpr
  have hF : (R ∘ (Subtype.val : M → E3)) ∘ e.symm=Subtype.val := by
    funext x
    exact R.apply_symm_apply x.1
  have hN : (R ∘ (fun x : M => N x)) ∘ e.symm=
      (fun x : R '' M => R (N (R.symm x))) := rfl
  rwa [hF,hN] at hT

/-- The same genuine biholomorphic assertion for every positive homothety. -/
theorem isComplexStructureOf_positive_scale {M : Set E3} {N : E3 → E3} {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) {c : ℝ} (hc : 0<c) :
    letI := S
    ∃ T : ChartedSpace ℂ ((fun x : E3 => c • x) '' M),
      IsComplexStructureOf ((fun x : E3 => c • x) '' M) (fun x => N (c⁻¹ • x)) T ∧
      letI := T
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (paperScaleImageHomeomorph c hc.ne' M) ∧
        ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (paperScaleImageHomeomorph c hc.ne' M).symm := by
  let e := paperScaleImageHomeomorph c hc.ne' M
  have hi := (isComplexStructureOf_iff_immersion M N S).mp hS
  have hr := immersionComplexStructure_scale hi hc
  obtain ⟨T,hT,hbi⟩ := immersionComplexStructure_transport hr e
  refine ⟨T,?_,hbi⟩
  apply (isComplexStructureOf_iff_immersion _ _ _).mpr
  have hF : (fun x : M => c • (x:E3)) ∘ e.symm=Subtype.val := by
    funext x
    exact smul_inv_smul₀ hc.ne' x.1
  have hN : (fun x : M => N x) ∘ e.symm=
      (fun x : (fun x : E3 => c • x) '' M => N (c⁻¹ • x)) := rfl
  rwa [hF,hN] at hT

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isComplexStructureOf_rotation
#print axioms TwoAxisHelicoid.Paper.isComplexStructureOf_positive_scale
