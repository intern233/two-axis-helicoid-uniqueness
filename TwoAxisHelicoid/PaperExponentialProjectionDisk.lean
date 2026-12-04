import TwoAxisHelicoid.PaperMultiplicativeLeafDiskLifts
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Over a disk of any finite logarithmic radius, transverse local graphs
of uniform relative radius and bounded height amplification fit into one
section when the starting relative height is sufficiently small. -/
theorem low_sheets_cover_arbitrary_logarithmic_disks
    {M:Type*} [TopologicalSpace M] [T2Space M]
    {ρ δ d:ℝ} (rp:0<ρ)(dp:0<δ)(lp:0<d) (R:ℝ)(Rpos:0<R) :
    ∃C η:ℝ,1≤C ∧ 0<η ∧ ∀(P:M→ℂ)(h r:M→ℝ),
      Continuous h → Continuous r → (∀q,0<h q) → (∀q,‖P q‖≤r q) →
      IsLocalHomeomorphOn P {q|h q<d*r q} →
      (∀y,h y<δ*r y → ∃ f:ball (P y) (ρ*r y)→M,Continuous f ∧
        (∀z:ball (P y) (ρ*r y),(z:ℂ)=P y→f z=y) ∧
        ∀z:ball (P y) (ρ*r y),P (f z)=z ∧ h (f z)≤8*h y) →
      ∀y:M,P y≠0→h y<η*‖P y‖ →
        ∃F:C(closedBall (0:ℂ) R,M),F ⟨0,mem_closedBall_self Rpos.le⟩=y ∧
          ∀z,P (F z)=Complex.exp z*P y ∧ h (F z)≤C*h y:=by
  let K:=closedBall (0:ℂ) R
  let :CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) R)
  let B':C(unitInterval×K,ℂ):=⟨fun z=>Complex.exp (((z.1:ℝ):ℂ)*(z.2:ℂ)),by fun_prop⟩
  let B:=B'.curry
  have start(z:K):B 0 z=1:=by simp [B,B']
  have bound(t:unitInterval)(z:K):Real.exp (-R)≤‖B t z‖:=by
    change _≤‖Complex.exp _‖
    rw [Complex.norm_exp];apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have n:‖(z:ℂ)‖≤R:=mem_closedBall_zero_iff.mp z.property
    have val: -R≤(z:ℂ).re:=by linarith [abs_re_le_norm (z:ℂ),neg_abs_le (z:ℂ).re]
    have h:=mul_le_mul_of_nonneg_left val t.property.1
    nlinarith [mul_le_mul_of_nonneg_right t.property.2 Rpos.le]
  obtain ⟨C,η,c1,ep,lift⟩:=compact_nonzero_paths_lift_on_scaled_low_sheets (M:=M) B rp dp lp
    (Real.exp_pos _) start bound
  refine ⟨C,η,c1,ep,?_⟩
  intro P h r ch cr pos norm loc sections y yn low
  obtain ⟨F,_,graph,fixed⟩:=lift P h r ch cr pos norm loc sections y yn low
  let z0:K:=⟨0,mem_closedBall_self Rpos.le⟩
  refine ⟨⟨fun z=>F (1,z),F.continuous.comp (Continuous.prodMk_right 1)⟩,
    fixed z0 (fun t=>by simp [B,B',z0]) 1,?_⟩
  intro z
  simpa [B,B'] using graph 1 z
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.low_sheets_cover_arbitrary_logarithmic_disks
