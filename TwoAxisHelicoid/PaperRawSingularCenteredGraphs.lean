import TwoAxisHelicoid.PaperRawDiskPatchContact
import TwoAxisHelicoid.PaperRawUniformSingularPlaques
import TwoAxisHelicoid.GraphPhysicalGeometry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Function Matrix Topology
open scoped Topology ContDiff

variable {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} {S L : Set E3}

/-- Physical graph coordinates on an actual smoothly filled singular leaf. -/
structure RawSingularCenteredGraph (A : BlowdownRegularAtlas s a l S L) (o : E3) (r : ℝ) where
  frame : (Fin 3→ℝ) ≃L[ℝ] (Fin 3→ℝ)
  orthogonal : ∀ v w,frame v ⬝ᵥ frame w=v ⬝ᵥ w
  height : ℂ→ℝ
  zero_height : height 0=0
  graphData : ∀ z∈ball (0:ℂ) r,ContDiffAt ℝ ∞ height z ∧ MinimalGraphEquation height z
  slope : ∀ z∈ball (0:ℂ) r,‖fderiv ℝ height z‖≤1/100
  leafPoint : E3
  leaf_regular : leafPoint∈L \ S
  intoLeaf : ∀ z∈ball (0:ℂ) r \ {0},o+coordinateToEuclidean (frame (euclideanGraph height z))∈A.leaf leafPoint

variable {A : BlowdownRegularAtlas s a l S L} {o:E3} {r:ℝ}

def RawSingularCenteredGraph.position (P : RawSingularCenteredGraph A o r) (z:ℂ) : Fin 3→ℝ :=
  P.frame (euclideanGraph P.height z) + WithLp.ofLp o

theorem RawSingularCenteredGraph.position_zero (P : RawSingularCenteredGraph A o r) :
    P.position 0=WithLp.ofLp o := by
  simp [position,euclideanGraph,P.zero_height]

theorem RawSingularCenteredGraph.position_derivative (P : RawSingularCenteredGraph A o r) {z:ℂ} (hz:z∈ball (0:ℂ) r) :
    fderiv ℝ P.position z=fderiv ℝ (P.frame ∘ euclideanGraph P.height) z := by
  have d := P.frame.hasFDerivAt.comp z
    ((euclideanGraph_contDiffAt (P.graphData z hz).1).differentiableAt (by simp)).hasFDerivAt
  exact (d.add_const (WithLp.ofLp o)).fderiv.trans d.fderiv.symm

def RawSingularCenteredGraph.patch (P : RawSingularCenteredGraph A o r) {d:ℝ} (dr:d≤r) :
    RawLeafMinimalPatch A (ball (0:ℂ) d) where
  toFun := P.position
  center := 0
  leafPoint := P.leafPoint
  leafPoint_mem := P.leaf_regular
  smoothAt := by
    intro z hz
    apply ContDiffAt.add _ contDiffAt_const
    exact P.frame.contDiff.contDiffAt.comp z
      (euclideanGraph_contDiffAt ((P.graphData z (ball_subset_ball dr hz)).1.of_le (by norm_num)))
  immersive := by
    intro z hz
    have hz' := ball_subset_ball dr hz
    have sm := (P.graphData z hz').1
    have d := P.frame.hasFDerivAt.comp z ((euclideanGraph_contDiffAt sm).differentiableAt (by simp)).hasFDerivAt
    rw [P.position_derivative hz',d.fderiv]
    exact P.frame.injective.comp (euclideanGraph_immersion (sm.differentiableAt (by simp)))
  minimal := by
    intro z hz
    have sm := P.graphData z (ball_subset_ball dr hz)
    have minG := (euclideanGraph_zero_mean_curvature_iff (sm.1.of_le (by norm_num))).mpr sm.2
    have m := coordinate_minimal_linear_similarity P.frame (k:=1)
      (fun b c => by simpa using P.orthogonal b c) minG
    change coordinateMeanCurvature (fun w => (P.frame ∘ euclideanGraph P.height) w + WithLp.ofLp o) z=0
    simpa only [one_smul,sub_neg_eq_add] using
      coordinate_minimal_dilation_translation (a:=(1:ℝ)) one_ne_zero (-WithLp.ofLp o) m
  punctured := by
    intro z hz ne
    have h := P.intoLeaf z ⟨ball_subset_ball dr hz,ne⟩
    rw [position,map_add,add_comm]
    exact h

/-- Canonical leaf patches exist simultaneously on all nonzero singular
points, with a uniform lower bound on radius relative to the distance
from the origin. The bound on the differential includes the center. -/
theorem raw_blowdown_has_uniform_centered_graphs
    (s : PaperSurface) (a : ℕ→ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ)≤atTop) {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits : ∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    ∃ c:ℝ,0<c ∧ ∀ o∈S,o≠0 → ∃ r:ℝ,c*‖o‖≤r ∧ r≤‖o‖/32 ∧ Nonempty (RawSingularCenteredGraph A o r) := by
  obtain ⟨c,cp,all⟩ := raw_blowdown_uniform_singular_plaques s a shrinks finer A blowup regular hits outside
  refine ⟨c,cp,?_⟩
  intro o so nz
  obtain ⟨r,T,u,y,rp,lo,hi,orth,u0,yr,sm,small,_⟩ := all o so nz
  refine ⟨r,lo,hi,⟨⟨T.symm,fun b c=>by simpa using (orth (T.symm b) (T.symm c)).symm,
    u,u0,sm,?_,y,yr,fun z hz=>(small z hz).2⟩⟩⟩
  intro z hz
  by_cases ne:z=0
  · subst z
    apply le_of_tendsto (((sm 0 hz).1.continuousAt_fderiv (by simp)).norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) rp) : ball (0:ℂ) r∈𝓝[≠] (0:ℂ))] with y ney hy
    exact (small y ⟨hy,ney⟩).1
  · exact (small z ⟨hz,ne⟩).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_has_uniform_centered_graphs
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.patch
