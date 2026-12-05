import TwoAxisHelicoid.PaperCentralPlaqueProjectionBounds
import TwoAxisHelicoid.PaperSingularPlaqueHeightCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex Matrix
open scoped Topology ContDiff
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}

theorem RawSingularCenteredGraph.spatial_point_decomposition
    {A:BlowdownRegularAtlas s a l S L} {o:E3} {r:ℝ} (Q:RawSingularCenteredGraph A o r) (y:E3) :
    y=coordinateToEuclidean (Q.position (Q.basePoint y))+
        Q.heightGap y • coordinateToEuclidean (Q.frame ![0,0,1]) :=
  (physicalPlaquePoint_inverse Q.frame Q.height o y).symm.trans
    (physicalPlaquePoint_vertical_decomposition Q.frame Q.height o (Q.heightGap y) (Q.basePoint y))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.spatial_point_decomposition
