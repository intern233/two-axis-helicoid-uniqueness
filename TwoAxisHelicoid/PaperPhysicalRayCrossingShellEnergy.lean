import TwoAxisHelicoid.PaperActualSubintervalCrossesClosedShell
import TwoAxisHelicoid.AngularDiskEnergy
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology Interval ENNReal

/-- A curve crossing a radial shell in parameter length at most d
uses at least its squared shell width divided by d in Dirichlet energy
inside that actual shell, even when the radius reverses repeatedly. -/
theorem ray_crossing_physical_shell_costs_energy {F D:ℝ→E3} {x y a b d:ℝ}
    (xy:x≤y) (dpos:0<d) (width:y-x≤d) (ab:a<b)
    (der:∀t∈Icc x y,HasDerivAt F (D t) t) (cd:ContinuousOn D (Icc x y))
    (inside:‖F y‖≤a) (outside:b≤‖F x‖) :
    ENNReal.ofReal ((b-a)^2/d) ≤ ∫⁻t in {t∈Icc x y|a≤‖F t‖ ∧ ‖F t‖≤b},ENNReal.ofReal (‖D t‖^2) := by
  have continuous:ContinuousOn F (Icc x y):=fun t ht=>(der t ht).continuousAt.continuousWithinAt
  obtain ⟨u,v,xu,uv,vy,cutU,cutV,between⟩:=actual_subinterval_crosses_closed_band
    (f:=fun t=> -‖F t‖) xy (neg_le_neg ab.le) continuous.norm.neg (neg_le_neg outside) (neg_le_neg inside)
  have atU:‖F u‖=b:=neg_injective cutU
  have atV:‖F v‖=a:=neg_injective cutV
  have strict:u<v:=uv.lt_of_ne (fun e=>ab.ne (atV.symm.trans (e ▸ atU)))
  have sub:Icc u v⊆Icc x y:=Icc_subset_Icc xu vy
  have intD:IntervalIntegrable D volume u v:=(cd.mono sub).intervalIntegrable_of_Icc uv
  have distBound:‖F v-F u‖≤ ∫t in u..v,‖D t‖:=by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>der t (sub (by simpa [uIcc_of_le uv] using ht))) intD]
    exact intervalIntegral.norm_integral_le_integral_norm uv
  have delta:b-a≤‖F v-F u‖:=by
    rw [←atU,←atV,←norm_neg (F v-F u),neg_sub]
    exact norm_sub_norm_le _ _
  have pos:0≤∫t in u..v,‖D t‖:= (norm_nonneg _).trans distBound
  have cs:=interval_integral_square_le strict (cd.mono sub).norm
  have sqnon:0≤∫t in u..v,‖D t‖^2:=intervalIntegral.integral_nonneg uv (fun _ _=>sq_nonneg _)
  have bound: (b-a)^2/d≤∫t in u..v,‖D t‖^2:=by
    apply (div_le_iff₀ dpos).mpr
    calc
      (b-a)^2 ≤ (∫t in u..v,‖D t‖)^2 := by gcongr; exact delta.trans distBound
      _ ≤ (v-u)*(∫t in u..v,‖D t‖^2) := cs
      _ ≤ (∫t in u..v,‖D t‖^2)*d := by rw [mul_comm];gcongr;linarith
  have ii:=((cd.mono sub).norm.pow 2).intervalIntegrable_of_Icc (μ:=volume) uv
  have change: ENNReal.ofReal (∫t in u..v,‖D t‖^2) = ∫⁻t in Ioc u v,ENNReal.ofReal (‖D t‖^2) := by
    rw [intervalIntegral.integral_of_le uv]
    exact ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le uv).mp ii)
      (.of_forall fun _=>sq_nonneg _)
  apply (ENNReal.ofReal_le_ofReal bound).trans
  rw [change]
  apply lintegral_mono_set
  intro t ht
  obtain ⟨l,h⟩:=between t (Ioc_subset_Icc_self ht)
  exact ⟨sub (Ioc_subset_Icc_self ht),neg_le_neg_iff.mp h,neg_le_neg_iff.mp l⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ray_crossing_physical_shell_costs_energy

