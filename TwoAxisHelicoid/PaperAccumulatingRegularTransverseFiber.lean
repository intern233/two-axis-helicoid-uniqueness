import TwoAxisHelicoid.PaperAccumulatingLimitFiberMultiplicity
import TwoAxisHelicoid.PaperConcentrationEqualsInfiniteSheets
import TwoAxisHelicoid.PaperInfiniteFiberForcesAreaConcentration
import TwoAxisHelicoid.PaperActualInfiniteNormalFiber
import TwoAxisHelicoid.PaperInfiniteSheetsOnWholeLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology MeasureTheory Function Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal RealInnerProductSpace
theorem BlowdownRegularAtlas.accumulating_limit_normal_heights_force_area_concentration
    {s:PaperSurface} {N:s.carrier→E3} (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (hx:x∈L \ P)
    (crowded:let n:=euclideanUnitChartNormal (A.patches x hx).position 0
             ∀ε>0,∃t:ℝ,x+t • n∈L ∧ t≠0 ∧ |t|<ε):
    x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  let Z:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  obtain ⟨U,near,B,rb⟩:=regular x hx.2
  have un:‖n‖=1:=euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 (mem_ball_self (by norm_num)))
  obtain ⟨B,D,Bp,dp,small,disks⟩:=local_curvature_gives_uniform_tangent_disks s A.positive ⟨U,near,B,finer rb⟩ N nc unit orth
  obtain ⟨v,vp,angles⟩:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside N unit orth (by norm_num:(0:ℝ)<1/4)
  let r:=min (D/24) (v/3)
  have rp:0<r:=lt_min (by positivity) (by positivity)
  apply (A.concentration_iff_unbounded_normal_fiber nc unit orth finer regular hits outside hx).mpr
  refine ⟨hx,unbounded_material_multiplicity_from_accumulating_limit_heights (l:Filter ℕ) _ {t:ℝ|x+t • n∈L} rp crowded ?_⟩
  intro t lim ht η ηp
  let y:=x+t • n
  let ρ:=min (η/4) r
  have ρp:0<ρ:=lt_min (by positivity) rp
  have rd:r≤D/24:=min_le_left _ _
  have rv:r≤v/3:=min_le_right _ _
  have ρr:ρ≤r:=min_le_right _ _
  have ρη:ρ≤η/4:=min_le_left _ _
  have disty:dist y x=|t|:=by simp only [y,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one]
  filter_upwards [disks,angles,finer (hits y lim (ball y ρ) (ball_mem_nhds y ρp))] with j gs tilt hr
  obtain ⟨p,pc⟩:=hr
  change dist (Z j p) y<ρ at pc
  have near:=dist_triangle (Z j p) y x
  rw [disty] at near
  obtain ⟨G⟩:=gs p (by change dist (Z j p) x<D/8;linarith)
  have σ:∃α:ℝ,(α=1 ∨ α= -1) ∧ ‖n-α • N p‖≤1/4:=by
    rcases tilt p (by change dist (Z j p) x<v;linarith) with plus|minus
    · exact ⟨1,Or.inl rfl,by simpa only [one_smul,norm_sub_rev n (N p)] using plus.le⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm n (N p)] using minus.le⟩
  obtain ⟨q,_,b,bd,hit⟩:=tangent_graph_component_meets_fixed_normal_line (A.positive j) G (unit p) Bp small un σ orth ρp (by linarith) pc
  refine ⟨t+b,by simpa only [add_sub_cancel_left] using (bd.trans_le (by linarith):|b|<η),q,?_⟩
  change Z j q=x+(t+b) • n
  rw [add_smul,←add_assoc]
  exact hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.accumulating_limit_normal_heights_force_area_concentration
