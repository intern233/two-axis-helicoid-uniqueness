import TwoAxisHelicoid.PaperSmoothPlaqueChordAngle
import TwoAxisHelicoid.PaperUniformRawNormal
import TwoAxisHelicoid.TubeGreenDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace

theorem actual_single_plaque_chord_angle {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (regular:∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀p,‖N p‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:¬HasDoubleNormalSheets s N a l S L x):
    let n:=euclideanUnitChartNormal (A.patches x reg).position 0
    ∃r>0,∀u∈L∩ball x r,∀v∈L∩ball x r,|inner ℝ (v-u) n|≤‖v-u‖/4:=by
  let P:=A.patches x reg
  let F:=coordinateToEuclidean ∘ P.position
  let n:=euclideanUnitChartNormal P.position 0
  have z0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have sm:ContDiffAt ℝ ∞ F 0:=coordinateToEuclidean.contDiff.contDiffAt.comp 0 (P.analytic _ z0).contDiffAt
  have dm:fderiv ℝ F 0=coordinateToEuclidean.comp (fderiv ℝ P.position 0):=(coordinateToEuclidean.hasFDerivAt.comp _ (P.analytic _ z0).differentiableAt.hasFDerivAt).fderiv
  have inj:Injective (fderiv ℝ F 0):=by rw [dm];exact surfaceCartesianEquiv.symm.injective.comp (P.regular _ z0)
  have perp (w:ℂ):inner ℝ (fderiv ℝ F 0 w) n=0:=by
    rw [dm]
    exact (real_inner_comm ..).trans (tube_unit_normal_tangent (P.regular 0 z0) w)
  obtain ⟨U,ou,angle⟩:=immersed_patch_tangential_chords sm inj n (euclideanUnitChartNormal_unit (P.regular _ z0)) perp
  have cov:=single_sheet_actual_patch_fills_nearby_support finer A reg regular hits N nc unit orth single P ou
  obtain ⟨r,rp,full⟩:=Metric.mem_nhds_iff.mp cov
  refine ⟨r,rp,?_⟩
  rintro u ⟨ul,ub⟩ v ⟨vl,vb⟩
  obtain ⟨z,zu,rfl⟩:=full ub ul
  obtain ⟨w,wu,rfl⟩:=full vb vl
  exact angle z zu w wu
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_single_plaque_chord_angle
