import TwoAxisHelicoid.PaperGraphCompanionChordEstimate
import TwoAxisHelicoid.PaperRescaledCompanionEuclideanSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem actual_single_leaf_local_companion_lipschitz
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) {x : E3} (hx : x ∈ L \ S) (origin : x ≠ 0)
    (regular : ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V → surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V)
    (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)
    (single : ¬ HasDoubleNormalSheets s N a l S L x) (small : Tendsto a atTop (𝓝 0))
    (K : Set s.carrier) (ck : IsCompact K) (Y R : s.carrier → Fin 3 → ℝ)
    (companion : ∀ (p : ℂ → s.carrier) (z : ℂ), p z ∉ K → DifferentiableAt ℝ (s.position ∘ p) z →
      DifferentiableAt ℝ (Y ∘ p) z ∧ ∀ v : ℂ,
        fderiv ℝ (Y ∘ p) z v = -(R (p z) ⨯₃ fderiv ℝ (s.position ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) z v)‖ = ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z v)‖) :
    let X := fun j (q : s.carrier) => a j • coordinateToEuclidean (s.position q)
    let W := fun j (q : s.carrier) => a j • coordinateToEuclidean (Y q)
    ∃ r > 0, ∀ᶠ j in (l : Filter ℕ), ∀ u v, dist (X j u) x < r → dist (X j v) x < r →
      dist (W j u) (W j v) ≤ 2 * dist (X j u) (X j v) := by
  intro X W
  obtain ⟨ρ,B,D,rp,_,room,graphs⟩ := raw_no_double_sheets_eventually_one_actual_tangent_graph finer A hx regular hits N nc unit orth single
  let r := min ρ (‖x‖/16)
  have xp := norm_pos_iff.mpr origin
  have pos : 0 < r := lt_min rp (by positivity)
  have side : r ≤ ρ := min_le_left _ _
  have size : r ≤ ‖x‖/16 := min_le_right _ _
  obtain ⟨b,bound⟩ := (ck.image (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).isBounded.subset_ball (0:E3)
  let C := max 1 b
  have cap (q : s.carrier) (hq : q ∈ K) : ‖coordinateToEuclidean (s.position q)‖ ≤ C := by
    have h := bound (mem_image_of_mem (coordinateToEuclidean ∘ s.position) hq)
    exact (show ‖coordinateToEuclidean (s.position q)‖ < b by simpa only [mem_ball,Function.comp_apply,dist_zero_right] using h).le.trans (le_max_right _ _)
  have vanish : Tendsto (fun j => ‖a j‖ * C) (l : Filter ℕ) (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using (small.mono_left finer).norm.mul_const C
  refine ⟨r,pos,?_⟩
  filter_upwards [graphs,vanish (Iio_mem_nhds (half_pos xp))] with j gj aj
  have escape (q : s.carrier) (near : dist (X j q) x < 5*r) : q ∉ K := by
    intro qk
    have low := dist_triangle x (X j q) 0
    rw [dist_zero_right,dist_zero_right,dist_comm x (X j q)] at low
    have upper : ‖X j q‖ ≤ ‖a j‖ * C := by
      rw [show ‖X j q‖ = ‖a j‖ * ‖coordinateToEuclidean (s.position q)‖ from norm_smul _ _]
      exact mul_le_mul_of_nonneg_left (cap q qk) (norm_nonneg _)
    change ‖a j‖ * C < ‖x‖ / 2 at aj
    linarith
  obtain ⟨p,_,G,cover⟩ := gj
  let π := G.complexParameter (unit p)
  have xeq (z : ℂ) : G.complexPosition (unit p) z = X j (π z) := by
    simp only [UniformTangentGraph.complexPosition,Function.comp_apply,map_smul,X,π]
  intro u v hu hv
  obtain ⟨cu,uc,h₁⟩ := cover u (hu.trans_le side)
  obtain ⟨cv,vc,h₂⟩ := cover v (hv.trans_le side)
  change π cu = u at h₁
  change π cv = v at h₂
  have cuD : cu ∈ ball 0 D := ball_subset_ball room.le uc
  have cvD : cv ∈ ball 0 D := ball_subset_ball room.le vc
  let F := fun z => coordinateToEuclidean (a j • Y (π z))
  have fme (z : ℂ) : F z = W j (π z) := map_smul _ _ _
  have chord := actual_tangent_companion_chord G (unit p) (F := F) (x := x) (r := r) cuD cvD
    (by rwa [xeq cu,h₁]) (by rwa [xeq cv,h₂]) (fun z zd near => by
      have dx := (G.complexPosition_smooth (unit p) zd).differentiableAt (by simp)
      obtain ⟨diff,law⟩ := raw_rescaled_euclidean_companion_speed s.position Y R K companion
        (A.positive j).ne' π (escape _ ((xeq z) ▸ near)) dx
      exact ⟨diff,fun b => (law b).trans_le (G.complexPosition_speed (unit p) zd b)⟩)
  simpa only [fme,xeq,h₁,h₂] using chord
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_single_leaf_local_companion_lipschitz

