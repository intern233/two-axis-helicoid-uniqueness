import TwoAxisHelicoid.PaperCentralSemilinearComparison
import TwoAxisHelicoid.PaperCentralPhysicalLaplacian

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

/-- Horizontal energy and finite boundary sign yield a quantitative disk estimate,
without any regularity of the planar domain boundary. -/
theorem bounded_horizontal_energy_disk_comparison {U : Set ℂ} {a : ℂ} {L R : ℝ}
    {v J : ℂ→ℝ} (op : IsOpen U) (ha : a∈U) (Lp : 0<L)
    (cv : ContinuousOn v (closure U∩closedBall a L))
    (cj : ContinuousOn J (closure U∩closedBall a L))
    (hv : ∀ z∈U∩ball a L,HarmonicAt v z)
    (hj : ∀ z∈U∩ball a L,AnalyticAt ℝ J z)
    (energy : ∀ z∈U∩ball a L,Real.exp (2*v z)≤(Δ J) z)
    (bound : ∀ z∈closure U∩closedBall a L,J z≤R^2)
    (edge : ∀ z∈frontier U∩closedBall a L,v z≤0) :
    v a ≤ (8/L^2)*(R^2-J a) := by
  let η:=8/L^2
  let Q:=J-(fun _ : ℂ=>R^2)
  let S:=v+η • Q
  have ηp : 0<η := by dsimp [η];positivity
  have big : 4<η*L^2 := by dsimp [η];field_simp;linarith
  have cv' : ContinuousOn S (closure U∩closedBall a L) :=
    cv.add ((cj.sub continuousOn_const).const_smul η)
  have ja {z : ℂ} (hz : z∈U∩ball a L) : AnalyticAt ℝ Q z := (hj z hz).sub analyticAt_const
  have ss {z : ℂ} (hz : z∈U∩ball a L) : AnalyticAt ℝ (η • Q) z := (ja hz).const_smul
  have test := central_semilinear_disk_comparison (S:=S) op ha Lp ηp big cv'
    (fun z hz=> (_root_.HarmonicAt.analyticAt (hv z hz)).add (ss hz)) (by
      intro z hz
      have hdz : (Δ v) z=0 := (hv z hz).2.self_of_nhds
      have hc : (Δ (fun _ : ℂ=>R^2)) z=0 := (harmonicAt_const (R^2)).2.self_of_nhds
      have hq : (Δ Q) z=(Δ J) z := by
        rw [show Q=J-(fun _ : ℂ=>R^2) from rfl,(hj z hz).contDiffAt.laplacian_sub contDiffAt_const,
          hc,sub_zero]
      have low : S z≤v z := by
        change v z+η*(J z-R^2)≤v z
        have hl:= bound z ⟨subset_closure hz.1,ball_subset_closedBall hz.2⟩
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ηp.le (sub_nonpos.mpr hl)]
      change _≤(Δ (v+η • Q)) z
      rw [(hv z hz).1.laplacian_add (ss hz).contDiffAt,hdz,zero_add,
        laplacian_smul η (ja hz).contDiffAt,hq,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by linarith)).trans (energy z hz)) ηp.le)
    (by
      intro z hz
      have h:=bound z ⟨hz.1.1,hz.2⟩
      change v z+η*(J z-R^2)≤0
      exact add_nonpos (edge z hz) (mul_nonpos_of_nonneg_of_nonpos ηp.le (sub_nonpos.mpr h)))
  change v a+η*(J a-R^2)≤0 at test
  change v a≤η*(R^2-J a)
  linarith

end
end TwoAxisHelicoid.Paper
