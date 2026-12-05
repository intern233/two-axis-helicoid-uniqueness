import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology

theorem all_original_material_in_one_fixed_window_of_a_true_singularity_belongs_to_every_sufficiently_large_original_ball_component_centered_in_the_same_window
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {z:E3}(nz:z≠0)(sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    {R:ℝ}(rp:0<R):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃δ>0,δ≤R ∧ ∀ᶠ i in atTop,∀q:s.carrier,X i q∈ball z δ → ∀r:ℝ,2*R≤r →
      (X i) ⁻¹' ball z δ ⊆ connectedComponentIn ((X i) ⁻¹' ball (X i q) r) q:=by
  intro X
  obtain ⟨e,ep,joins⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap sh nz sing R rp
  refine ⟨min e R,lt_min ep rp,min_le_right _ _,?_⟩
  filter_upwards [joins] with i joined q sq r rr w sw
  have path:=joined q w (ball_subset_ball (min_le_left _ _) sq) (ball_subset_ball (min_le_left _ _) sw)
  have into:(X i) ⁻¹' ball z R ⊆ (X i) ⁻¹' ball (X i q) r:=by
    intro v hv
    apply mem_ball.mpr
    have bd:=mem_ball.mp sq
    have src:=mem_ball.mp hv
    have tri:=dist_triangle (X i v) z (X i q)
    rw [dist_comm z (X i q)] at tri
    linarith only [src,bd,min_le_right e R,tri,rr]
  obtain ⟨γ,hγ⟩:=path
  have incl:Set.range γ⊆(X i) ⁻¹' ball (X i q) r:=by rintro _ ⟨t,rfl⟩;exact into (hγ t)
  exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0,γ.source⟩ incl ⟨1,γ.target⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_in_one_fixed_window_of_a_true_singularity_belongs_to_every_sufficiently_large_original_ball_component_centered_in_the_same_window
