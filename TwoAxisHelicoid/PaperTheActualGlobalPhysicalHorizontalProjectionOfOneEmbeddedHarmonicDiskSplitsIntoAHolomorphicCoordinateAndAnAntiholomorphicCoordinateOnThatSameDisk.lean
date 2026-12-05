import TwoAxisHelicoid.PaperEveryActualSingleLeafThroughANonflatHeightHasAGlobalEmbeddedHarmonicConformalUnitDiskParameter
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import Mathlib.Analysis.Complex.Harmonic.Analytic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- A complex-valued real-linear physical projection of a single harmonic disk is globally the sum of two conjugate analytic coordinates. The two physical spatial functions are single-valued on the whole leaf of an embedded disk. -/
theorem every_embedded_harmonic_physical_disk_has_two_global_holomorphic_horizontal_coordinates_whose_sum_with_conjugation_is_its_actual_projection
    (Z:ℂ→E3)(P:E3→L[ℝ]ℂ)(Λ:Set E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=Λ)(geo:∀w∈complexUnitDisk,HarmonicAt Z w):
    ∃A B:ℂ→ℂ,∃α β:E3→ℂ, AnalyticOnNhd ℂ A complexUnitDisk ∧ AnalyticOnNhd ℂ B complexUnitDisk ∧
      (∀w∈complexUnitDisk,A w=α (Z w) ∧ B w=β (Z w)) ∧ ContinuousOn α Λ ∧ ContinuousOn β Λ ∧
      ∀q∈Λ,P q=α q+starRingEnd ℂ (β q):=by
  classical
  let Pr:=Complex.reCLM.comp P
  let Pi:=Complex.imCLM.comp P
  have Hr:HarmonicOnNhd (Pr∘Z) (ball (0:ℂ) 1):=fun w hw=>(geo _ hw).comp_CLM Pr
  have Hi:HarmonicOnNhd (Pi∘Z) (ball (0:ℂ) 1):=fun w hw=>(geo _ hw).comp_CLM Pi
  obtain ⟨F,af,rf⟩:=Hr.exists_analyticOnNhd_ball_re_eq
  obtain ⟨G,ag,rg⟩:=Hi.exists_analyticOnNhd_ball_re_eq
  let A(w:ℂ):ℂ:=(F w+I*G w)/2
  let B(w:ℂ):ℂ:=(F w-I*G w)/2
  have aa:AnalyticOnNhd ℂ A complexUnitDisk:=fun w hw=>(af w hw|>.add (analyticAt_const.mul (ag w hw))).div_const
  have ab:AnalyticOnNhd ℂ B complexUnitDisk:=fun w hw=>(af w hw|>.sub (analyticAt_const.mul (ag w hw))).div_const
  have split(w:ℂ)(hw:w∈complexUnitDisk):P (Z w)=A w+starRingEnd ℂ (B w):=by
    have r:(F w).re=(P (Z w)).re:=rf hw
    have s:(G w).re=(P (Z w)).im:=rg hw
    apply Complex.ext
    · rw [Complex.add_re,Complex.conj_re]
      simp [A,B,Complex.mul_re,r]
      ring
    · rw [Complex.add_im,Complex.conj_im]
      simp [A,B,Complex.mul_im,s]
      ring
  let X:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let f:=invFun X
  have right(q:E3)(hq:q∈Λ):X (f q)=q:=invFun_eq (show q∈range X from by change q∈range (fun w:complexUnitDisk=>Z (w:ℂ));rwa [ran])
  have left(w:complexUnitDisk):f (X w)=w:=leftInverse_invFun emb.injective w
  have fcont:Continuous (fun q:Λ=>f q):=emb.isInducing.continuous_iff.mpr (by
    have eq:X ∘ (fun q:Λ=>f q)=Subtype.val:=funext fun q=>right q q.property
    rw [eq];exact continuous_subtype_val)
  let phys (Q:ℂ→ℂ)(q:E3):ℂ:=Q (f q:ℂ)
  have equal(Q:ℂ→ℂ)(w:ℂ)(hw:w∈complexUnitDisk):Q w=phys Q (Z w):=by
    have eq:=left ⟨w,hw⟩
    exact congrArg Q (congrArg Subtype.val eq).symm
  have ct(Q:ℂ→ℂ)(aq:AnalyticOnNhd ℂ Q complexUnitDisk):ContinuousOn (phys Q) Λ:=continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp aq.continuousOn).comp fcont)
  refine ⟨A,B,phys A,phys B,aa,ab,fun w hw=>⟨equal A w hw,equal B w hw⟩,ct A aa,ct B ab,?_⟩
  intro q hq
  have st:=split ((f q):ℂ) (f q).property
  change P (X (f q))=phys A q+starRingEnd ℂ (phys B q) at st
  rwa [right q hq] at st
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_embedded_harmonic_physical_disk_has_two_global_holomorphic_horizontal_coordinates_whose_sum_with_conjugation_is_its_actual_projection
