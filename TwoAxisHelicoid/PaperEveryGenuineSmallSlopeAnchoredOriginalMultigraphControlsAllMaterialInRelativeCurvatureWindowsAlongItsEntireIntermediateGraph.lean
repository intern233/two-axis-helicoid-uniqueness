import TwoAxisHelicoid.PaperEveryPointOfTheIntermediateRingOfAnActualAnchoredMultigraphHasOneUniformAmbientCurvatureBall
import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At every intermediate projected radius of one sufficiently flat genuine CM graph,
all original material in a fixed relative tube satisfies the curvature estimate
needed for logarithmic continuation. The constants and the compact core precede
the chosen graph and its physical scale. -/
theorem a_single_sufficiently_flat_anchored_multigraph_controls_all_original_curvature_on_proportional_spatial_windows_along_its_whole_intermediate_annulus :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ σ₀ > 0, ∃ Q > 0, ∀ n : ℕ, ∃ J > 0, ∀ s : PaperSurface,
      ∃ B > 0, ∀ a > 0, ∀ q : s.carrier,
      let X := fun p : s.carrier => a • coordinateToEuclidean (s.position p)
      let Y := fun p : s.carrier => a • s.position p
      ∀ {ℓ L σ b : ℝ} (G : OriginalAnchoredBlowupGraph X Y q ℓ L n σ b),
      2 ≤ n → 0 < ℓ → 0 ≤ σ → σ ≤ σ₀ →
      ∀ w ∈ almostFlatLogRegion (ℓ/4) L G.α n,
      let ρ := Real.exp w.re
      J*ℓ ≤ ρ → 8*ρ < L → a*B+Q*ρ ≤ ‖X q‖ →
      ∀p : s.carrier, dist (X p) (X (G.Ψ w)) ≤ ρ/(1000*C) →
      surfaceCurvatureScale Y p ≤ 4*C/ρ := by
  obtain ⟨η,Q,ep,es,qp,balls⟩ := every_test_ring_point_of_an_anchored_original_graph_controls_curvature_on_a_whole_material_ball
  let C := 1/η
  have c1 : 1≤C := (le_div_iff₀ ep).mpr (by linarith only [es])
  have cp : 0<C := zero_lt_one.trans_le c1
  refine ⟨C,c1,η/100,by positivity,4*(Q+1),by positivity,?_⟩
  intro n
  let E := 4+2*Real.pi*(n:ℝ)
  have E4 : 4≤E := by dsimp only [E];nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n : (0:ℝ)≤n)]
  let J := 100*E/η
  have jp : 0<J := div_pos (by linarith only [E4]) ep
  refine ⟨J,jp,?_⟩
  intro s
  obtain ⟨B,bp,reg⟩ := balls s
  refine ⟨B,bp,?_⟩
  intro a ap q X Y ℓ L σ b G turns lp sn small w hw ρ deep outer room p near
  have rp : 0<ρ := Real.exp_pos _
  have deep' : 100*(E*ℓ)≤η*ρ := by
    rw [mul_comm η ρ,←div_le_iff₀ ep]
    convert deep using 1; dsimp only [J]; ring
  have Er : 0< E*ℓ := mul_pos (by linarith only [E4]) lp
  have one : η≤1 := by linarith only [es]
  have Erho : η*ρ≤ρ := mul_le_of_le_one_left rp.le one
  have Eℓ : 4*ℓ≤E*ℓ := mul_le_mul_of_nonneg_right E4 lp.le
  have lr : ℓ≤ρ := by linarith only [deep',Eℓ,Erho,lp]
  have ltL : ℓ<L := by linarith only [lr,outer,rp]
  have radial : Real.log ℓ≤w.re := (Real.log_le_log lp lr).trans_eq (Real.log_exp _)
  have phys (v:s.carrier) : X v=coordinateToEuclidean (Y v) := (map_smul _ _ _).symm
  have height := G.height_le_of_inner_anchor phys lp ltL sn hw radial
  change |G.u w|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+ρ) at height
  have en : 2*Real.pi*(n:ℝ)*ℓ=E*ℓ-4*ℓ := by dsimp only [E];ring
  rw [en] at height
  have arg : E*ℓ-4*ℓ+ρ≤2*ρ := by linarith only [deep',Erho,Er,lp]
  have shallow : |G.u w|≤η*ρ/8 := by
    nlinarith only [height,mul_le_mul_of_nonneg_left arg sn,mul_le_mul_of_nonneg_right small rp.le,Eℓ,deep',mul_pos ep rp]
  have sq := pstar_sc_norm_lg G.graph.orthogonal (G.graph.graph w hw)
  rw [←phys,←phys] at sq
  change dist (X (G.Ψ w)) (X q)^2=ρ^2+(G.u w)^2 at sq
  have lo : ρ≤dist (X (G.Ψ w)) (X q) := (sq_le_sq₀ rp.le dist_nonneg).mp (by linarith only [sq,sq_nonneg (G.u w)])
  have upper : |G.u w|≤ρ := by linarith only [shallow,Erho,rp]
  have hi : dist (X (G.Ψ w)) (X q)≤3*ρ := (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [sq,pow_le_pow_left₀ (abs_nonneg _) upper 2,sq_abs (G.u w),sq_nonneg ρ])
  have scale : ρ/(1000*C)=η*ρ/1000 := by dsimp only [C];field_simp [ep.ne']
  have bound := reg a ap q G w hw turns lp sn (by linarith only [small,ep]) rp outer
    (by change E*ℓ≤η*(ρ/2);linarith only [deep',Er]) lo hi shallow room p
    (near.trans_lt (by rw [scale];linarith only [mul_pos ep rp]))
  have bigger : 2/(η*ρ) ≤ 4*C/ρ := by dsimp only [C];apply (div_le_div_iff₀ (mul_pos ep rp) rp).mpr;field_simp [ep.ne'] ; nlinarith only [mul_pos ep rp,rp]
  exact bound.trans bigger
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_sufficiently_flat_anchored_multigraph_controls_all_original_curvature_on_proportional_spatial_windows_along_its_whole_intermediate_annulus
