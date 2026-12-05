import TwoAxisHelicoid.PaperBothTrueSpatialHalfTurnsActByExactConjugationsInOnePhysicalPunctureCoordinate
import TwoAxisHelicoid.EmbeddedTorusAxesNormalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold ComplexConjugate
/-- The genuine puncture cut along either contained axis has an actual
two-valued locally constant side label outside a compact core. The physical
half-turn about the common perpendicular exchanges its two values. -/
theorem the_two_sides_of_either_original_straight_axis_at_the_puncture_are_exchanged_by_the_actual_third_half_turn
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)(ax:x1Axis⊆M)(az:x3Axis⊆M)
    {C:Set E3}(axis:C=x1Axis ∨ C=x3Axis):
    ∃(J:M≃ₜM)(tag:M→ℝ)(K:Set M),IsCompact K ∧ (∀p,(J p:E3)=halfTurnY_E3 (p:E3)) ∧
      (∀p,tag p=1 ∨ tag p= -1) ∧ ∀p∉K,(p:E3)∉C→
        (tag=ᶠ[𝓝 p] fun _=>tag p) ∧ tag (J p)= -(tag p):=by
  let _:=T
  obtain ⟨D,f,g,_,mf,mg,act⟩:=both_original_half_turns_act_by_the_two_exact_reflections_in_one_genuine_holomorphic_puncture_coordinate raw normal hT ax az
  let J:=g.trans f
  have spatial(p:M):(J p:E3)=halfTurnY_E3 (p:E3):=by
    change coordinateToEuclidean (WithLp.ofLp (f (g p):E3))=halfTurnY_E3 (coordinateToEuclidean (WithLp.ofLp (p:E3)))
    rw [mf,mg,halfTurnY_E3_coord]
    apply congrArg coordinateToEuclidean
    funext i
    fin_cases i <;> simp [halfTurnX,halfTurnZ,halfTurnY]
  have negates:∀ᶠ p in cocompact M,D.coord (J p)= -(D.coord p):=by
    filter_upwards [act,g.isClosedEmbedding.tendsto_cocompact.eventually act] with p atp atg
    change D.coord (f (g p))=_
    rw [atg.2.2.2.1,atp.2.2.2.2]
    simp
  obtain ⟨P,zero⟩:∃P:ℂ→L[ℝ]ℝ,∀ᶠ p in cocompact M,P (D.coord p)=0→(p:E3)∈C:=by
    rcases axis with rfl|rfl
    · refine ⟨Complex.imCLM,?_⟩
      filter_upwards [act] with p q
      intro eq
      change (D.coord p).im=0 at eq
      have fix:f p=p:=D.coord.injOn q.2.1 q.1 (q.2.2.2.1.trans (Complex.ext (by simp) (by simp [eq])))
      have hf:=mf p
      rw [fix] at hf
      obtain ⟨t,et⟩:=(halfTurnX_fixed_iff _).mp hf.symm
      exact ⟨t,congrArg coordinateToEuclidean et⟩
    · refine ⟨Complex.reCLM,?_⟩
      filter_upwards [act] with p q
      intro eq
      change (D.coord p).re=0 at eq
      have fix:g p=p:=D.coord.injOn q.2.2.1 q.1 (q.2.2.2.2.trans (Complex.ext (by simp [eq]) (by simp)))
      have hf:=mg p
      rw [fix] at hf
      refine ⟨(p:E3) 2,?_⟩
      apply PiLp.ext
      intro i
      have u:=congrFun hf 0
      have v:=congrFun hf 1
      change (p:E3) 0= -(p:E3) 0 at u
      change (p:E3) 1= -(p:E3) 1 at v
      fin_cases i
      · change (0:ℝ)=(p:E3) 0;linarith
      · change (0:ℝ)=(p:E3) 1;linarith
      · rfl
  let tag:=fun p:M=>if 0<P (D.coord p) then (1:ℝ) else -1
  obtain ⟨K,ck,ok⟩:=mem_cocompact.mp (act.and (negates.and zero))
  refine ⟨J,tag,K,ck,spatial,fun p=>by by_cases h:0<P (D.coord p) <;> simp [tag,h],?_⟩
  intro p off away
  have al:=ok off
  have nz:P (D.coord p)≠0:=fun eq=>away (al.2.2 eq)
  have ct:ContinuousAt (fun z=>P (D.coord z)) p:=P.continuous.continuousAt.comp (D.coord.continuousAt al.1.1)
  have neg:P (D.coord (J p))= -(P (D.coord p)):=by rw [al.2.1,map_neg]
  rcases lt_or_gt_of_ne nz with h|h
  · have hn:=not_lt.mpr h.le
    refine ⟨?_,by simp [tag,neg,hn,h]⟩
    filter_upwards [ct.tendsto.eventually (gt_mem_nhds h)] with q hq
    simp [tag,hn,not_lt.mpr hq.le]
  · refine ⟨?_,by simp [tag,neg,h,h.not_gt]⟩
    filter_upwards [ct.tendsto.eventually (lt_mem_nhds h)] with q hq
    simp [tag,h,hq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_sides_of_either_original_straight_axis_at_the_puncture_are_exchanged_by_the_actual_third_half_turn
