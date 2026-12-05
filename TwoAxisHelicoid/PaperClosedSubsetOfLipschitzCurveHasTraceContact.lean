import TwoAxisHelicoid.PaperDifferentiableHeightCurveTraceContact
import Mathlib.Analysis.Calculus.Rademacher
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace MeasureTheory NNReal

/-- A closed nonempty set locally contained in a single Lipschitz height
graph has a strict two-plane upper contact in that same neighborhood.
At attained differentiability parameters use the tangent-line quadratic.
Two omitted parameters instead enclose a compact, relatively open piece. -/
theorem closed_subset_of_lipschitz_height_graph_has_two_plane_maximum
    {Z:Set E3} (closed:IsClosed Z) {z:E3} (inside:z∈Z) {r:ℝ} (rp:0<r)
    (h:E3→L[ℝ]ℝ) (γ:ℝ→E3) {K:ℝ≥0} (lip:LipschitzWith K γ)
    (inverse:LeftInverse h γ) (graph:∀y∈Z∩ball z r, γ (h y)=y) :
    ∃ p∈Z∩ball z r,HasStrictTwoPlaneMaximum Z p := by
  let a:=h z
  have zEq:γ a=z:=graph z ⟨inside,mem_ball_self rp⟩
  let ε:=r/(4*((K:ℝ)+1))
  have kp:0<(K:ℝ)+1:=by positivity
  have ep:0<ε:=by dsimp [ε];positivity
  have closeness (t:ℝ) (lo:a-ε≤t) (hi:t≤a+ε) : dist (γ t) z<r/2 := by
    have dt:dist t a≤ε:=by rw [Real.dist_eq];exact abs_le.mpr ⟨by linarith,by linarith⟩
    have b:dist (γ t) z≤(K:ℝ)*ε:=by
      rw [←zEq];exact (lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left dt K.coe_nonneg)
    have id:((K:ℝ)+1)*ε=r/4:=by dsimp [ε];field_simp
    linarith
  have chooseDiff {u v:ℝ} (lt:u<v) : ∃t∈Ioo u v,DifferentiableAt ℝ γ t := by
    have hv:(volume (Ioo u v))≠0:=by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr lt)
    apply Measure.exists_mem_of_measure_ne_zero_of_ae hv
    exact ae_restrict_of_ae lip.ae_differentiableAt
  obtain ⟨u,hu,du⟩:=chooseDiff (show a-ε<a by linarith)
  obtain ⟨v,hv,dv⟩:=chooseDiff (show a<a+ε by linarith)
  have interior (t:ℝ) (lo:u≤t) (hi:t≤v) : dist (γ t) z < r/2 :=
    closeness t (hu.1.le.trans lo) (hi.trans hv.2.le)
  have uv:u≤v:=hu.2.le.trans hv.1.le
  have contact (t:ℝ) (lo:u≤t) (hi:t≤v) (dt:DifferentiableAt ℝ γ t) (belongs:γ t∈Z) :
      ∃p∈Z∩ball z r,HasStrictTwoPlaneMaximum Z p := by
    have gr:γ t∈ball z r:= (interior t lo hi).trans (half_lt_self rp)
    refine ⟨γ t,⟨belongs,gr⟩,differentiable_height_graph_has_strict_two_plane_maximum Z h γ inverse t dt ?_⟩
    filter_upwards [isOpen_ball.mem_nhds gr] with y hy
    exact fun zy=>graph y ⟨zy,hy⟩
  by_cases lower:γ u∈Z
  · exact contact u le_rfl uv du lower
  by_cases upper:γ v∈Z
  · exact contact v uv le_rfl dv upper
  let D:Set E3:=(closedBall z (r/2) ∩ Z) ∩ h ⁻¹' Icc u v
  have comp:IsCompact D:=((isCompact_closedBall z (r/2)).inter_right closed).inter_right
    (isClosed_Icc.preimage h.continuous)
  have nonempty:D.Nonempty:=⟨z,⟨mem_closedBall_self (half_pos rp).le,inside⟩,hu.2.le,hv.1.le⟩
  have near (p:E3) (pD:p∈D) : p∈ball z (r/2) ∧ h p∈Ioo u v := by
    have pR : p∈ball z r := lt_of_le_of_lt pD.1.1 (half_lt_self rp)
    have same:=graph p ⟨pD.1.2,pR⟩
    have inBall:=interior (h p) pD.2.1 pD.2.2
    rw [same] at inBall
    exact ⟨inBall,lt_of_le_of_ne pD.2.1 (fun e=>lower ((congrArg γ e).trans same ▸ pD.1.2)),
      lt_of_le_of_ne pD.2.2 (fun e=>upper ((congrArg γ e.symm).trans same ▸ pD.1.2))⟩
  obtain ⟨p,pD,d⟩:=compact_isolated_piece_has_strict_two_plane_maximum (Z:=Z) comp nonempty (by
    intro p pD
    have hit:=near p pD
    filter_upwards [isOpen_ball.mem_nhds hit.1, h.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hit.2)] with y hy yi
    exact fun inZ=>⟨⟨ball_subset_closedBall hy,inZ⟩,yi.1.le,yi.2.le⟩)
  exact ⟨p,⟨pD.1.2,lt_of_le_of_lt pD.1.1 (half_lt_self rp)⟩,d⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_subset_of_lipschitz_height_graph_has_two_plane_maximum
