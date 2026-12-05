import TwoAxisHelicoid.PaperGenuineSecondaryCurvatureConcentrationAtTheLimitOfARemoteMarkedSequenceIsAlwaysRealizedByStrongCoresWithinVanishingNormalizedTrueMaterialPathLengthOfThoseMarks
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

theorem a_single_shrinking_normalized_radius_preserves_divergence_of_true_curvature_mass_and_area_even_when_area_is_measured_in_the_larger_center_curvature_units
    {l:Filter ℕ}(finer:l≤atTop){G τ:ℕ→ℝ}(gg:Tendsto G l atTop)(pos:∀ᶠ i in l,0<τ i)
    (mass area:ℕ→ℝ→ℝ)
    (allMass:∀ρ>0,Tendsto (fun i=>mass i ρ) l atTop)
    (allArea:∀ρ>0,Tendsto (fun i=>area i ρ/(ρ*τ i)^2) l atTop):
    ∃d:ℕ→ℝ,(∀i,0<d i) ∧ Tendsto d l (𝓝 0) ∧ (∀ᶠ i in l,(G i)⁻¹≤(d i)^2) ∧
      Tendsto (fun i=>mass i (d i)) l atTop ∧ Tendsto (fun i=>area i (d i)/(τ i)^2) l atTop := by
  let h:=fun k:ℕ=>(k:ℝ)+1
  have hp(k:ℕ):0<h k:=by dsimp only [h];positivity
  let P:=fun k i=>h k≤ mass i (h k)⁻¹ ∧ (h k)^3≤ area i (h k)⁻¹/((h k)⁻¹*τ i)^2 ∧ (h k)^2≤G i
  have each(k:ℕ):∀ᶠ i in l,P k i:=((allMass _ (inv_pos.mpr (hp k))).eventually_ge_atTop _).and (((allArea _ (inv_pos.mpr (hp k))).eventually_ge_atTop _).and (gg.eventually_ge_atTop _))
  obtain ⟨j,jg,ok⟩:=diverging_diagonal_of_eventually_each finer P each
  let H:=fun i=>h (j i)
  have hg:Tendsto H l atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (j i:ℝ)≤H i by dsimp only [H,h];linarith))
    exact tendsto_natCast_atTop_atTop.comp jg
  refine ⟨fun i=>(H i)⁻¹,fun i=>inv_pos.mpr (hp _),tendsto_inv_atTop_zero.comp hg,?_,tendsto_atTop_mono' _ (ok.mono (fun _ f=>f.1)) hg,?_⟩
  · filter_upwards [ok] with i data
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos (hp _)) data.2.2
  · apply tendsto_atTop_mono' _ _ hg
    filter_upwards [ok,pos] with i data tp
    have pp:0<H i:=hp _
    have bound:(H i)^3*((H i)⁻¹*τ i)^2≤ area i (H i)⁻¹:=(le_div_iff₀ (sq_pos_of_pos (mul_pos (inv_pos.mpr pp) tp))).mp data.2.1
    apply (le_div_iff₀ (sq_pos_of_pos tp)).mpr
    exact (show H i*(τ i)^2=(H i)^3*((H i)⁻¹*τ i)^2 by field_simp [pp.ne']).trans_le bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_shrinking_normalized_radius_preserves_divergence_of_true_curvature_mass_and_area_even_when_area_is_measured_in_the_larger_center_curvature_units
