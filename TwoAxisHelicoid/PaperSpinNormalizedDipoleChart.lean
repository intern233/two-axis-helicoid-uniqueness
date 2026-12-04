import TwoAxisHelicoid.PaperSpinTwoPointSmoothDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem spin_normalized_dipole_chart {p q:Y} (ne:p≠q):∃e:OpenPartialHomeomorph Y ℂ,
    p∈e.source ∧ q∈e.source ∧ e p=0 ∧ e q=1 ∧ closedBall (0:ℂ) 2⊆e.target ∧
    (∀x∈e.source,ContMDiffAt P P ∞ e x) ∧ (∀z∈e.target,ContMDiffAt P P ∞ e.symm z):=by
  obtain ⟨c,a,r,rp,big,ps,qs,cp,bq,fw,bw⟩:=spin_two_points_in_smooth_round_chart p q
  let b:=c q-a
  have nz:b≠0:=by
    intro z
    exact ne (c.injOn ps qs (cp.trans (sub_eq_zero.mp z).symm))
  let D:ℂ ≃ₘ^∞⟮P,P⟯ ℂ:=
    {toFun:=fun z=>a+b*z,invFun:=fun z=>(z-a)/b,
     left_inv:=fun z=>by field_simp;ring,
     right_inv:=fun z=>by field_simp;ring,
     contMDiff_toFun:=(show ContDiff ℝ ∞ (fun z:ℂ=>a+b*z) by fun_prop).contMDiff,
     contMDiff_invFun:=(show ContDiff ℝ ∞ (fun z:ℂ=>(z-a)/b) by fun_prop).contMDiff}
  let e:=c.trans D.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e,⟨ps,mem_univ _⟩,⟨qs,mem_univ _⟩,?_,?_,?_,?_,?_⟩
  · change (c p-a)/b=0
    simp [cp]
  · change b/b=1
    exact div_self nz
  · intro z hz
    refine ⟨mem_univ _,big ?_⟩
    have zz:‖z‖≤2:=by simpa only [mem_closedBall,dist_zero_right] using hz
    change dist (a+b*z) a≤3*r
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul]
    exact (mul_le_mul_of_nonneg_left zz (norm_nonneg b)).trans (by dsimp [b];linarith)
  · intro x hx
    exact D.symm.contMDiff.contMDiffAt.comp x (fw x hx.1)
  · intro z hz
    exact (bw _ hz.2).comp z D.contMDiff.contMDiffAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_normalized_dipole_chart
