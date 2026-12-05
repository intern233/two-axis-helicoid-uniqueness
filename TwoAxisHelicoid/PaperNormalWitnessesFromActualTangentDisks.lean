import TwoAxisHelicoid.PaperConvergingRadialTangentPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
theorem converging_radial_disks_give_joint_position_and_normal_witnesses
    {M:Type*} (Y:ℕ→M→E3) (V:ℕ→Set M) (N:M→E3) (v m:ℕ→E3) {n:E3} (vc:Tendsto v atTop (𝓝 n))
    (ones:∀ᶠ i in atTop,‖v i‖=1) (signs:∀ᶠ i in atTop,m i=v i ∨ m i= -v i)
    (charts:∀T:ℝ,0<T→∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀u:E3,‖u‖<T→inner ℝ u (v i)=0→
      ∃q∈V i,dist (Y i q) (v i+u)<η ∧ ‖N q-m i‖<η):
    ∀x:E3,inner ℝ x n=1→∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ i:ℕ in atTop,
      ∃q∈V i,dist (Y i q) x<ρ ∧ (‖N q-n‖<ε ∨ ‖N q+n‖<ε):=by
  intro x eq ρ ε rp ep
  let W:=fun i=>{q:M|q∈V i ∧ (‖N q-n‖<ε ∨ ‖N q+n‖<ε)}
  have all(T:ℝ)(tp:0<T)(η:ℝ)(hp:0<η):∀ᶠ i:ℕ in atTop,∀u:E3,‖u‖<T→inner ℝ u (v i)=0→
      ∃q∈W i,dist (Y i q) (v i+u)<η:=by
    have half:=half_pos ep
    filter_upwards [signs,(Metric.tendsto_nhds.mp vc) _ half,charts T tp (min η (ε/2)) (lt_min hp half)] with i sign small row
    intro u hu ort
    obtain ⟨q,qv,close,nc⟩:=row u hu ort
    have near:dist (N q) (m i)<ε/2:=by rw [dist_eq_norm];exact nc.trans_le (min_le_right _ _)
    have tri {z:E3}(h:dist (m i) z<ε/2):dist (N q) z<ε:=by linarith only [dist_triangle (N q) (m i) z,near,h]
    refine ⟨q,⟨qv,?_⟩,close.trans_le (min_le_left _ _)⟩
    rcases sign with h|h
    · left;simpa only [dist_eq_norm] using tri (z:=n) (h ▸ small)
    · right;have h':dist (m i) (-n)<ε/2:=by rw [h,dist_neg_neg];exact small
      simpa only [dist_eq_norm,sub_neg_eq_add] using tri h'
  filter_upwards [converging_radial_tangent_disks_fill_offset_plane Y W v vc ones all x eq ρ rp] with i hi
  obtain ⟨q,qv,gap⟩:=hi
  exact ⟨q,qv.1,gap,qv.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.converging_radial_disks_give_joint_position_and_normal_witnesses
