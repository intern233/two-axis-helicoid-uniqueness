import TwoAxisHelicoid.PaperUniformControlOfTheProjectedFirstDerivativesOfOneFamilyOfChartsGivesMaterialInverseSectionsOnOneFixedClosedCentralDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology NNReal
/-- Retain one uniform Lipschitz bound on the inverse parameter branch on the
whole fixed projected disk. This allows further rescaling of the same sheets. -/
theorem planar_immersion_jets_have_uniformly_lipschitz_inverse_branches_on_a_fixed_closed_projection_disk
    {ι:Type*}{l:Filter ι}{F:ι→ℂ→ℂ}{E:ℂ≃L[ℝ]ℂ}{R:ℝ}(_rp:0<R)
    (base:Tendsto (fun i=>F i 0) l (𝓝 0))
    (diff:∀i z,z∈ball (0:ℂ) R→DifferentiableAt ℝ (F i) z)
    (jet:∀ε:ℝ,0<ε→∃d:ℝ,0<d ∧ d<R ∧ ∀ᶠ i in l,∀z∈closedBall (0:ℂ) d,‖fderiv ℝ (F i) z-(E:ℂ→L[ℝ]ℂ)‖≤ε):
    ∃d r:ℝ,∃K:ℝ≥0,0<d ∧ d<R ∧ 0<r ∧ r<1 ∧ ∀ᶠ i in l,∃g:ℂ→ℂ,LipschitzOnWith K g (closedBall 0 r) ∧
      F i 0∈ball 0 r ∧ g (F i 0)=0 ∧ ∀y∈closedBall 0 r,g y∈closedBall (0:ℂ) d ∧ F i (g y)=y ∧ Surjective (fderiv ℝ (F i) (g y)):=by
  let B:=‖(E.symm:ℂ→L[ℝ]ℂ)‖₊
  have bp:0<B:=E.symm.norm_pos
  let c:ℝ≥0:=B⁻¹/2
  have cp:0<c:=by dsimp only [c];positivity
  have cb:c<B⁻¹:=half_lt_self (inv_pos.mpr bp)
  obtain ⟨d₀,p₀,dR,small⟩:=jet c (by exact_mod_cast cp)
  have restricted(ε:ℝ)(ep:0<ε):∃d:ℝ,0<d ∧ d<d₀ ∧ ∀ᶠ i in l,∀z∈closedBall (0:ℂ) d,‖fderiv ℝ (F i) z-(E:ℂ→L[ℝ]ℂ)‖≤ε:=by
    obtain ⟨d,dp,_,o⟩:=jet ε ep
    exact ⟨min d (d₀/2),lt_min dp (half_pos p₀),(min_le_right _ _).trans_lt (half_lt_self p₀),o.mono fun _ hi _ hz=>hi _ (closedBall_subset_closedBall (min_le_left _ _) hz)⟩
  obtain ⟨d,r,dp,dd,rr,r1,all⟩:=uniformly_converging_projected_first_jets_with_invertible_central_limit_have_inverse_branches_on_one_fixed_closed_disk p₀ base (fun i z hz=>diff i z (ball_subset_ball dR.le hz)) restricted
  refine ⟨d,r,(B⁻¹-c)⁻¹,dp,dd.trans dR,rr,r1,?_⟩
  filter_upwards [small,all] with i near ex
  obtain ⟨g,_,inr,base',sur⟩:=ex
  have app:ApproximatesLinearOn (F i) (E:ℂ→L[ℝ]ℂ) (ball 0 d₀) c:=by
    intro z hz w hw
    exact (convex_ball (0:ℂ) d₀).norm_image_sub_le_of_norm_fderiv_le' (fun z hz=>diff i z (ball_subset_ball dR.le hz)) (fun z hz=>near z (ball_subset_closedBall hz)) hw hz
  have anti:=app.antilipschitzWith (Or.inr cb)
  refine ⟨g,?_,inr,base',sur⟩
  intro x hx y hy
  have a:=anti (⟨g x,closedBall_subset_ball dd (sur x hx).1⟩:ball (0:ℂ) d₀) ⟨g y,closedBall_subset_ball dd (sur y hy).1⟩
  change edist (g x) (g y)≤_ * edist (F i (g x)) (F i (g y)) at a
  rwa [(sur x hx).2.1,(sur y hy).2.1] at a
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planar_immersion_jets_have_uniformly_lipschitz_inverse_branches_on_a_fixed_closed_projection_disk
