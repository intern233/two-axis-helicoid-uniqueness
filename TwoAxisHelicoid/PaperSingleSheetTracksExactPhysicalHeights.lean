import TwoAxisHelicoid.PaperSingleSheetConnectedBall
import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Intermediate values on real, connected pieces of the rescaled original surface
give exact level crossings in an arbitrary spatial neighbourhood of a single point. -/
theorem BlowdownRegularAtlas.actual_exact_scalar_level_near_single_sheet_crossing
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ p,‖N p‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:¬HasDoubleNormalSheets s N a l S L x)
    {g:E3→ℝ} (cg:Continuous g) {c:ℝ}
    (crossing:∀ r>0, ∃ y∈L, ∃ z∈L, dist y x<r ∧ dist z x<r ∧ g y<c ∧ c<g z) :
    ∀ r>0, ∀ᶠ j in (l:Filter ℕ), ∃ p:s.carrier,
      dist (a j • coordinateToEuclidean (s.position p)) x<r ∧ g (a j • coordinateToEuclidean (s.position p))=c := by
  intro r rp
  let X := fun j (p:s.carrier) => a j • coordinateToEuclidean (s.position p)
  obtain ⟨ρ,ρp,parts⟩ := blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball
    finer A reg regular hits outside N nc unit orth single rp
  obtain ⟨y,yl,z,zl,dy,dz,low,high⟩ := crossing ρ ρp
  have ly : ball x ρ ∩ g ⁻¹' Iio c ∈ 𝓝 y :=
    inter_mem (isOpen_ball.mem_nhds dy) ((isOpen_Iio.preimage cg).mem_nhds low)
  have lz : ball x ρ ∩ g ⁻¹' Ioi c ∈ 𝓝 z :=
    inter_mem (isOpen_ball.mem_nhds dz) ((isOpen_Ioi.preimage cg).mem_nhds high)
  filter_upwards [parts,finer (hits y yl _ ly),finer (hits z zl _ lz)] with j part left right
  obtain ⟨W,conn,contains,sub⟩ := part
  obtain ⟨p,nearP,lo⟩ := left
  obtain ⟨q,nearQ,hi⟩ := right
  have cont : Continuous (g ∘ X j) := cg.comp ((continuous_const (y:=a j)).smul
    (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous))
  obtain ⟨t,win,eq⟩ := conn.intermediate_value (contains p nearP) (contains q nearQ)
    cont.continuousOn ⟨le_of_lt lo,le_of_lt hi⟩
  exact ⟨t,sub t win,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.actual_exact_scalar_level_near_single_sheet_crossing
