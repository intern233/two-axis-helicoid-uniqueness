import TwoAxisHelicoid.PaperPhysicalFlatPlaneOfConcentrationLeaves
import TwoAxisHelicoid.PaperEquatorialGridSubsequenceWitnesses
import TwoAxisHelicoid.PaperNonzeroEquatorialGrid
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
def equatorialSecondaryNormalEvent (s:PaperSurface) (N:s.carrier→E3) (a:ℕ→ℝ)
    (n:E3) (g:ℕ→E3) (i:ℕ) (z:E3) (j:ℕ):Prop:=
  0<‖z‖→∀k:Fin (i+1),∃p:s.carrier,dist ((a j/‖z‖) • coordinateToEuclidean (s.position p)) (g k.val)<1/((i:ℝ)+1) ∧
      (‖N p-n‖<1/((i:ℝ)+1) ∨ ‖N p+n‖<1/((i:ℝ)+1))

theorem BlowdownRegularAtlas.equatorialSecondaryNormalEvent_eventually
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (finer:(l:Filter ℕ)≤atTop) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (uN:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {n:E3} (flat:IsFlatBlowdownPlane A n 0) (g:ℕ→E3) (plane:∀m,inner ℝ (g m) n=0) (nz:∀m,g m≠0)
    (i:ℕ) (z:E3):∀ᶠ j in (l:Filter ℕ),equatorialSecondaryNormalEvent s N a n g i z j:=by
  by_cases pos:0<‖z‖
  · let E:=1/((i:ℝ)+1)
    have ep:0<E:=by dsimp [E];positivity
    have one(k:Fin (i+1)):∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,dist ((a j/‖z‖) • coordinateToEuclidean (s.position p)) (g k.val)<E ∧
      (‖N p-n‖<E ∨ ‖N p+n‖<E):=by
      have out:‖z‖ • g k.val∉P:=fun h=>smul_ne_zero pos.ne' (nz _) (iso h)
      have ph:inner ℝ (‖z‖ • g k.val) n=0:=by rw [real_inner_smul_left,plane,mul_zero]
      filter_upwards [A.flat_plane_eventually_realized_with_normals finer regular hits outside N uN orth flat out ph (mul_pos pos ep) ep] with j ⟨p,close,sign⟩
      have eq:‖z‖ • ((a j/‖z‖) • coordinateToEuclidean (s.position p))=a j • coordinateToEuclidean (s.position p):=by
        rw [smul_smul,show ‖z‖*(a j/‖z‖)=a j by field_simp]
      rw [←eq,dist_smul₀,Real.norm_eq_abs,abs_of_pos pos] at close
      exact ⟨p,lt_of_mul_lt_mul_left close pos.le,sign⟩
    filter_upwards [Filter.eventually_all.mpr one] with j hj
    exact fun _ k=>hj k
  · exact Eventually.of_forall (fun _ p=>False.elim (pos p))

def originalScalesRecoverPlaneNormals (s:PaperSurface) (N:s.carrier→E3) (β:ℕ→ℝ) (n:E3):Prop:=
  ∀x:E3,inner ℝ x n=0→∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ j in atTop,∃p:s.carrier,
      dist (β j • coordinateToEuclidean (s.position p)) x<ρ ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε)

theorem selected_secondary_events_recover_normals {s:PaperSurface} {N:s.carrier→E3} {a:ℕ→ℝ} {n:E3} {g:ℕ→E3}
    (dense:∀x:E3,inner ℝ x n=0→∀r:ℝ,0<r→∃k:ℕ,dist (g k) x<r)
    {k:ℕ→ℕ} {Z:ℕ→E3} (radius:∀i,0<‖Z i‖)
    (row:∀i,equatorialSecondaryNormalEvent s N a n g i (Z i) (k i)):
    originalScalesRecoverPlaneNormals s N (fun i=>a (k i)/‖Z i‖) n:=
  equatorial_original_witnesses_on_every_subsequence _ N n g dense
    (fun i j le=>row i (radius i) ⟨j,by omega⟩) id tendsto_id
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.equatorialSecondaryNormalEvent_eventually
#print axioms TwoAxisHelicoid.Paper.selected_secondary_events_recover_normals
