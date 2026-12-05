import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperSingleSheetConnectedBall
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

def FirstMergerRawBlowdown.coreTrace {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(b:ℝ):Set E3:=
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
  materialSetTrace D.l (fun i=>Y i '' closure (connectedComponentIn ((Y i) ⁻¹' ball 0 b) core))

def FirstMergerRawBlowdown.detachedTrace {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(b:ℝ):Set E3:=
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
  materialSetTrace D.l (fun i=>Y i '' (connectedComponentIn ((Y i) ⁻¹' ball 0 b) core)ᶜ)

/-- An interior overlap of the original core and detached traces on a
regular blowdown leaf forces two actual normal sheets at that very point. -/
theorem FirstMergerRawBlowdown.regular_overlap_forces_true_double_sheets
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(b:ℝ){y:E3}
    (yb:‖y‖<b)(coreHit:y∈D.coreTrace b)(detHit:y∈D.detachedTrace b)(off:y∉D.P)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L y:=by
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • X w
  let C:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  have inside:y∈D.L:=by
    by_contra miss
    obtain ⟨U,nb,away⟩:=D.outside y miss
    obtain ⟨i,avoid,_,⟨v,_,rfl⟩,hit⟩:=(Filter.Eventually.and (D.finer away) (coreHit U nb)).exists
    exact avoid v hit
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  by_contra single
  let δ:=b-‖y‖
  have dp:0<δ:=sub_pos.mpr yb
  obtain ⟨r,rp,parts⟩:=blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball D.finer D.atlas
    ⟨inside,off⟩ (D.regular y off) D.hits D.outside _ nc un orth single dp
  obtain ⟨i,⟨A,con,contains,near⟩,⟨_,⟨p,hp,rfl⟩,pc⟩,⟨_,⟨q,hq,rfl⟩,qc⟩⟩:=
    (parts.and ((coreHit (ball y r) (ball_mem_nhds y rp)).and (detHit (ball y r) (ball_mem_nhds y rp)))).exists
  have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have sub:A⊆(Y i) ⁻¹' ball 0 b:=by
    intro v hv
    apply mem_ball_zero_iff.mpr
    have bd:=dist_triangle (Y i v) y 0
    rw [dist_zero_right,dist_zero_right] at bd
    have h:dist (Y i v) y < b-‖y‖:=near _ hv
    linarith
  have ap:p∈A:=contains _ pc
  have aq:q∈A:=contains _ qc
  have orig:p∈C i:=by
    by_contra miss
    have fr:p∈frontier (C i):=⟨hp,fun h=>miss (interior_subset h)⟩
    let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
    have level:=component_frontier_lies_on_level (ct.dist (continuous_const (y:=(0:E3)))) fr
    have eq:‖Y i p‖=b:=by simpa only [dist_zero_right] using level
    exact (mem_ball_zero_iff.mp (sub ap)).ne eq
  have qp:=con.subset_connectedComponentIn ap sub aq
  have ident:=connectedComponentIn_eq orig
  exact hq (ident ▸ qp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.regular_overlap_forces_true_double_sheets

