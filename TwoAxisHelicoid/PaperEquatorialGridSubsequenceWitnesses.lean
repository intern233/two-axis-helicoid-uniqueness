import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Function Topology InnerProductSpace

/-- Increasing finite grid approximations persist as simultaneous
positional and normal witnesses for every point of the plane after
any further subsequence extraction. -/
theorem equatorial_original_witnesses_on_every_subsequence {M:Type*}
    (X:ℕ→M→E3)(N:M→E3)(m:E3)(grid:ℕ→E3)
    (dense:∀x:E3,inner ℝ x m=0→∀r:ℝ,0<r→∃k:ℕ,dist (grid k) x<r)
    (all:∀i k:ℕ,k ≤ i→∃p:M,dist (X i p) (grid k)<1/((i:ℝ)+1) ∧
      (‖N p-m‖<1/((i:ℝ)+1) ∨ ‖N p+m‖<1/((i:ℝ)+1)))
    (φ:ℕ→ℕ)(far:Tendsto φ atTop atTop):
    ∀x:E3,inner ℝ x m=0→∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ j in atTop,∃p:M,
      dist (X (φ j) p) x<ρ ∧ (‖N p-m‖<ε ∨ ‖N p+m‖<ε):=by
  intro x xp ρ ε rp ep
  obtain ⟨k,close⟩:=dense x xp (ρ/2) (half_pos rp)
  have dec:Tendsto (fun j=>1/((φ j:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp far
  have near:=dec.eventually (gt_mem_nhds (lt_min (half_pos rp) ep))
  filter_upwards [far (eventually_ge_atTop k),near] with j large fine
  obtain ⟨p,sp,norm⟩:=all (φ j) k large
  have a:=fine.trans_le (min_le_left _ _)
  have b:=fine.trans_le (min_le_right _ _)
  have t:=dist_triangle (X (φ j) p) (grid k) x
  exact ⟨p,by linarith, norm.imp (fun h=>h.trans b) (fun h=>h.trans b)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.equatorial_original_witnesses_on_every_subsequence
