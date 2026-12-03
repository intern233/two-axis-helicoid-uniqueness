import TwoAxisHelicoid.PaperCentralHorizontalEnergyComparison

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

def centralGaussSide (direct : Bool) (X : ℂ→Fin 3→ℝ) (w : ℂ) : ℂ :=
  if direct then immersionGaussMap X w else (immersionGaussMap X w)⁻¹

theorem normalized_height_gauss_side_analytic_ne_zero {X : ℂ→Fin 3→ℝ} {z : ℂ} {b : ℝ}
    (direct : Bool) (H : ∀ i, HarmonicAt (fun w=>X w i) z)
    (C : ConformalCoordinateDerivatives X z)
    (height : (fun w=>X w 2) =ᶠ[𝓝 z] fun w=>w.re+b) :
    AnalyticAt ℂ (centralGaussSide direct X) z ∧ centralGaussSide direct X z≠0 := by
  have dh : fderiv ℝ (fun w=>X w 2) z = reCLM :=
    height.fderiv_eq.trans ((reCLM.hasFDerivAt (x:=z)).add_const b).fderiv
  have h2 : immersionComplexCoefficient X z 2≠0 := by simp [immersionComplexCoefficient,scalarComplexCoefficient,dh]
  have null:=immersionComplexCoefficient_null C
  have ag : AnalyticAt ℂ (immersionGaussMap X) z :=
    nullGauss_analyticAt_of_height (fun i=>scalarComplexCoefficient_analyticAt (H i)) null h2
  have nz : immersionGaussMap X z≠0 := nullGauss_ne_zero_of_height null h2
  cases direct
  · exact ⟨ag.inv nz,inv_ne_zero nz⟩
  · exact ⟨ag,nz⟩

/-- The quantitative central-domain estimate uses the actual immersion and its
Gauss map. Its finite boundary can be arbitrarily irregular. -/
theorem actual_central_gauss_side_disk_bound {X : ℂ→Fin 3→ℝ} {U : Set ℂ} {a : ℂ}
    {L R b m : ℝ} (direct : Bool) (op : IsOpen U) (ha : a∈U) (lp : 0<L) (mp : 0≤m)
    (H : ∀ z∈closure U∩closedBall a L, ∀ i,HarmonicAt (fun w=>X w i) z)
    (C : ∀ z∈closure U∩closedBall a L,ConformalCoordinateDerivatives X z)
    (height : ∀ z∈closure U∩closedBall a L,(fun w=>X w 2)=ᶠ[𝓝 z] fun w=>w.re+b)
    (radius : ∀ z∈closure U∩closedBall a L,centralHorizontalSquare X z≤R^2)
    (edge : ∀ z∈frontier U∩closedBall a L,Real.log ‖centralGaussSide direct X z‖≤m) :
    Real.log ‖centralGaussSide direct X a‖≤m+(8/L^2)*(R^2-centralHorizontalSquare X a) := by
  let G:=centralGaussSide direct X
  let V:=fun z=>Real.log ‖G z‖-m
  have inclusion : U∩ball a L⊆closure U∩closedBall a L :=
    inter_subset_inter subset_closure ball_subset_closedBall
  have hg (z : ℂ) (hz : z∈closure U∩closedBall a L) : AnalyticAt ℂ G z ∧ G z≠0 :=
    normalized_height_gauss_side_analytic_ne_zero direct (H z hz) (C z hz) (height z hz)
  have hv (z : ℂ) (hz : z∈closure U∩closedBall a L) : HarmonicAt V z :=
    ((hg z hz).1.harmonicAt_log_norm (hg z hz).2).sub (harmonicAt_const m)
  have hj (z : ℂ) (hz : z∈closure U∩closedBall a L) : AnalyticAt ℝ (centralHorizontalSquare X) z :=
    centralHorizontalSquare_analytic (H z hz 0) (H z hz 1)
  have bound:=bounded_horizontal_energy_disk_comparison (v:=V) op ha lp
    (fun z hz=>(hv z hz).1.continuousAt.continuousWithinAt)
    (fun z hz=>(hj z hz).continuousAt.continuousWithinAt) (fun z hz=>hv z (inclusion hz))
    (fun z hz=>hj z (inclusion hz)) (by
      intro z zI
      have hz:=inclusion zI
      have sp:=actual_normalized_height_horizontal_laplacian (H z hz 0) (H z hz 1) (C z hz) (height z hz)
      have sel : ‖G z‖^2≤(Δ (centralHorizontalSquare X)) z := by
        cases direct
        · exact sp.2
        · exact sp.1
      apply le_trans _ sel
      calc
        Real.exp (2*V z) ≤ Real.exp (2*Real.log ‖G z‖) :=
          Real.exp_le_exp.mpr (by dsimp only [V];linarith)
        _=‖G z‖^2 := by rw [two_mul,Real.exp_add,←sq,Real.exp_log (norm_pos_iff.mpr (hg z hz).2)]
      ) radius (fun z hz=>sub_nonpos.mpr (edge z hz))
  change Real.log ‖G a‖-m≤_ at bound
  change Real.log ‖G a‖≤_
  linarith

end
end TwoAxisHelicoid.Paper
