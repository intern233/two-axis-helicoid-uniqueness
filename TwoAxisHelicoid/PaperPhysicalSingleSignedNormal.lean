import TwoAxisHelicoid.PaperPreconnectedNormalSignChoice
import TwoAxisHelicoid.PaperSingleSheetConnectedBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S)


variable (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)

include finer regular hits outside nc unit orth in
/-- At any actual single-sheet point every nearby point on the rescaled original
surface has the same limiting signed normal, uniformly throughout a true
spatial neighborhood. The choice of normal used to label the original sheets
can be different from the physical normal being transported. -/
theorem BlowdownRegularAtlas.single_leaf_signed_normal_limit
    (single : ¬ HasDoubleNormalSheets s N a l S L x)
    (R : s.carrier → E3) (rc : Continuous R) (ru : ∀ q, ‖R q‖ = 1)
    (ro : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (R q) = 0) :
    let v := euclideanUnitChartNormal (A.patches x xr).position 0
    ∃ n : E3, (n = v ∨ n = -v) ∧ ‖n‖ = 1 ∧ ∀ ε > 0, ∃ ρ > 0, ∀ᶠ j in (l:Filter ℕ),
      ∀ q : s.carrier, dist (a j • coordinateToEuclidean (s.position q)) x < ρ → dist (R q) n < ε := by
  intro v
  let X := fun j (q : s.carrier) => a j • coordinateToEuclidean (s.position q)
  obtain ⟨γ,conv⟩ := local_set_hits_have_full_converging_selection X (hits x xr.1)
  have cg := conv.mono_left finer
  obtain ⟨σ,sign,cl⟩ := regular_seq_unit_normal_tendsto ru ro A finer regular hits outside xr cg
  let n := σ • v
  have alt : n = v ∨ n = -v := by
    rcases sign with pos|neg
    · exact Or.inl (by simp only [n,pos,one_smul])
    · exact Or.inr (by simp only [n,neg,neg_one_smul])
  have vu : ‖v‖ = 1 := euclideanUnitChartNormal_unit ((A.patches x xr).regular 0 (mem_ball_self (by norm_num)))
  have nu : ‖n‖ = 1 := by rcases alt with h|h <;> simp only [h,norm_neg,vu]
  have signed (m : E3) : coreNormalDistance m n = coreNormalDistance m v := by
    rcases alt with h|h
    · rw [h]
    · rw [h,core_normal_distance_neg_right]
  refine ⟨n,alt,nu,?_⟩
  intro ε ep
  let r := min ε 1
  have rp : 0 < r := lt_min ep zero_lt_one
  obtain ⟨δ,dp,unoriented⟩ := A.all_physical_normals_near_regular_point ru ro finer regular hits outside xr rp
  obtain ⟨ρ,ap,physical⟩ := blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball finer A xr
    (regular x xr.2) hits outside N nc unit orth single dp
  refine ⟨ρ,ap,?_⟩
  filter_upwards [unoriented,physical,cg (ball_mem_nhds x ap),cl (ball_mem_nhds n rp)] with j un ⟨W,con,inside,center⟩ atPoint nPoint
  have point : γ j ∈ W := inside _ atPoint
  have all := preconnected_oriented_normal_choice con rc nu (min_le_right ε 1)
    (fun q qw => (signed (R q)).trans_lt (un q (center q qw))) point nPoint
  exact fun q h => (all q (inside q h)).trans_le (min_le_left ε 1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_signed_normal_limit
