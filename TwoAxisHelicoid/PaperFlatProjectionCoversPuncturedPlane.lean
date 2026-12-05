import TwoAxisHelicoid.PaperDiskRadialLimitExtension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped NNReal

/-- Inverse disks extend to the distance from the unique possible projected
missing value, even if the source metric is incomplete. -/
theorem pointed_inverse_disk_until_only_missing_value {M : Type*} [MetricSpace M]
    {F : M → ℂ} (loc : IsLocalHomeomorph F) (p : M) {K : ℝ≥0}
    (lip : ∀ r (g : PointedProjectionDisk F p r), LipschitzOnWith K g.lift (ball (F p) r))
    (b : ℂ) (only : ∀ u : ℕ → M, CauchySeq u → (¬ ∃ m,Tendsto u atTop (𝓝 m)) →
      Tendsto (F ∘ u) atTop (𝓝 b)) :
    Nonempty (PointedProjectionDisk F p (dist (F p) b)) := by
  by_contra failed
  obtain ⟨r,_,lt,g,z,hz,cu,missing,cv⟩ := maximal_projection_has_missing_radial_end loc p failed lip
  have eq := tendsto_nhds_unique cv (only _ cu missing)
  rw [Metric.mem_sphere,eq,dist_comm] at hz
  exact lt.ne hz.symm

/-- A nonempty local Euclidean projection with uniformly Lipschitz inverse
disks and only one possible missing value covers the whole punctured plane. -/
theorem flat_projection_range_contains_punctured_plane {M : Type*} [MetricSpace M]
    [Nonempty M] {F : M → ℂ} (loc : IsLocalHomeomorph F) {K : ℝ≥0}
    (lip : ∀ p r (g : PointedProjectionDisk F p r), LipschitzOnWith K g.lift (ball (F p) r))
    (b : ℂ) (only : ∀ u : ℕ → M, CauchySeq u → (¬ ∃ m,Tendsto u atTop (𝓝 m)) →
      Tendsto (F ∘ u) atTop (𝓝 b)) :
    ({b}ᶜ : Set ℂ) ⊆ range F := by
  have disk (p : M) : ball (F p) (dist (F p) b) ⊆ range F := by
    obtain ⟨g⟩ := pointed_inverse_disk_until_only_missing_value loc p (lip p) b only
    exact fun z hz => ⟨g.lift z,g.right_inv z hz⟩
  let U := ({b}ᶜ : Set ℂ)
  have openRange := loc.isOpenMap.isOpen_range
  have relative : ∀ z ∈ U, z ∈ closure (range F) → z ∈ range F := by
    intro z off close
    have nz : z ≠ b := off
    have pos := dist_pos.mpr nz
    obtain ⟨w,⟨p,rfl⟩,near⟩ := Metric.mem_closure_iff.mp close (dist z b / 3) (by positivity)
    have tri := dist_triangle z (F p) b
    apply disk p
    change dist z (F p) < dist (F p) b
    linarith
  have sets : (Subtype.val : U → ℂ) ⁻¹' range F = Subtype.val ⁻¹' closure (range F) := by
    ext z
    exact ⟨fun h => subset_closure h,relative z z.property⟩
  let _ : ConnectedSpace U := Subtype.connectedSpace
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) b)
  have clopen : IsClopen ((Subtype.val : U → ℂ) ⁻¹' range F) :=
    ⟨sets ▸ isClosed_closure.preimage continuous_subtype_val,openRange.preimage continuous_subtype_val⟩
  obtain ⟨w,wb,wr⟩ := (dense_compl_singleton b).exists_mem_open openRange (range_nonempty F)
  have full := clopen.eq_univ ⟨⟨w,wb⟩,wr⟩
  intro z hz
  exact (Set.eq_univ_iff_forall.mp full) ⟨z,hz⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.flat_projection_range_contains_punctured_plane
