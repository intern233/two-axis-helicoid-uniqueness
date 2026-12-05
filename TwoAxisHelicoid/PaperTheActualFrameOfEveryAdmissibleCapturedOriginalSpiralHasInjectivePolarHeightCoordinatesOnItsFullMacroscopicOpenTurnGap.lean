import TwoAxisHelicoid.PaperTheEntireOpenGapBetweenGenuineConsecutiveOriginalTurnsIsTransverseAndEveryMaterialComponentIsAGlobalGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

theorem polar_radius_angle_and_material_height_are_jointly_unique_in_the_full_normalized_open_turn_gap_of_every_genuine_captured_disk_spiral
    {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y:M→Fin 3→ℝ}{V:Set M}{t β s R_loc C₂ C₃ ε:ℝ}{N:ℕ}
    (d:ThinSlabVerticalDisk M Y V t β){p:M}(g:ThinSlabPairGraph d p s R_loc N ε C₂ C₃)
    (band:GenuineOriginalTurnGapGeometry d g)(hs_pos:0<s)(hN:24≤N)(big:8≤C₂)(hscale:8*C₂*100*s<R_loc):
    let v:=fun x:ℝ×ℝ=>band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
    InjOn otherHalfBandMap (otherHalfBandCoordSet ((3/4:ℝ)*s) ((7/24:ℝ)*R_loc/C₂)
      (g.α+Real.pi/2) (g.α+2*Real.pi*((N-1:ℕ):ℝ)-Real.pi/2) v):=by
  intro v
  have hC₂_pos:0<C₂:=by linarith
  have hR_pos:0<R_loc:=(by positivity : 0<8*C₂*100*s).trans hscale
  have hs_out:100*s<R_loc/(2*C₂):=by
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<2*C₂)]
    nlinarith only [hscale,mul_pos hC₂_pos hs_pos]
  let r_in_ext : ℝ := (3 / 4 : ℝ) * s
  let r_out_ext : ℝ := (7 / 24 : ℝ) * R_loc / C₂
  let φ_a : ℝ := g.α + Real.pi / 2
  let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  let u_pol : ℝ × ℝ → ℝ := fun x => band.u ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  have hr_in_ext_pos : 0 < r_in_ext := by dsimp [r_in_ext]; positivity
  have hr_ext_lt : r_in_ext < r_out_ext := by
    dsimp [r_in_ext, r_out_ext]
    have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [h1, hs_out, hs_pos]
  have hmargin_in : s / 4 < (2 / 5 : ℝ) * r_in_ext := by dsimp [r_in_ext]; linarith only [hs_pos]
  have hmargin_out : (8 / 5 : ℝ) * r_out_ext < R_loc / (2 * C₂) := by
    dsimp [r_out_ext]
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : (8 / 5 : ℝ) * ((7 / 24 : ℝ) * R_loc / C₂) = (7 / 15 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, h1, h2]
  have hmargin_lo : g.α + 1 ≤ φ_a := by dsimp [φ_a]; linarith only [Real.pi_gt_three]
  have hmargin_hi : φ_b + 2 * Real.pi + 1 ≤ g.α + 2 * Real.pi * (N : ℝ) := by
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    dsimp [φ_b]; nlinarith only [hN1, Real.pi_gt_three]
  have hdom_ext_g : ∀ x ∈ Icc r_in_ext r_out_ext ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro x hx
    have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
    refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hmargin_in, hx.1.1, hr_in_ext_pos]),
            by simp; exact Real.log_lt_log hρ_pos (by linarith only [hmargin_out, hx.1.2, hr_in_ext_pos, hr_ext_lt]),
            by simp; linarith only [hmargin_lo, hx.2.1],
            by simp; linarith only [hmargin_hi, hx.2.2]⟩
  exact OtherHalfBand.map_injOn (show OtherHalfBand r_in_ext r_out_ext φ_a φ_b u_pol from
    { r_in_pos := hr_in_ext_pos
      radii := hr_ext_lt
      angles := by
        have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
        dsimp [φ_a, φ_b]; nlinarith only [hN1, Real.pi_pos]
      continuousU := fun x hx => by
        have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
        have hcont_re : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ)) x :=
          ContinuousAt.comp Complex.continuous_ofReal.continuousAt
            (ContinuousAt.comp (Real.continuousAt_log hρ_pos.ne') continuous_fst.continuousAt)
        have hcont_im : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * I) x :=
          (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const
        have hu_at : ContinuousAt band.u ((fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x) :=
          (band.primary.smooth _ (hdom_ext_g x hx)).continuousAt
        exact (ContinuousAt.comp (g := band.u)
          (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hu_at (hcont_re.add hcont_im)).continuousWithinAt
      strictSep := fun ρ hρ φ hφ => by
        have hm1 := hdom_ext_g (ρ, φ) ⟨hρ, ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩⟩
        have hm2 := hdom_ext_g (ρ, φ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩⟩
        have heq : (Real.log ρ : ℂ) + (φ : ℂ) * I + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
        simpa [u_pol, heq] using band.order _ hm1 (heq ▸ hm2) })
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.polar_radius_angle_and_material_height_are_jointly_unique_in_the_full_normalized_open_turn_gap_of_every_genuine_captured_disk_spiral
