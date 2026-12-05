import TwoAxisHelicoid.PaperEntireRegularOffsetPlaneFromDeepComponents
import TwoAxisHelicoid.PaperActualSecondaryConcentrationPlaneAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
structure ActualRegularOffsetPlane (s:PaperSurface) (β:ℕ→ℝ) (n:E3) where
  P:Set E3
  L:Set E3
  l:Ultrafilter ℕ
  atlas:BlowdownRegularAtlas s β l P L
  finer:(l:Filter ℕ)≤atTop
  singular:∀x∈P,∀U∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,β i • coordinateToEuclidean (s.position q)∈U ∧
      C<surfaceCurvatureScale (fun t=>β i • s.position t) q
  regular:∀x∉P,∃U∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,β i • coordinateToEuclidean (s.position q)∈U→
      surfaceCurvatureScale (fun t=>β i • s.position t) q≤C
  hits:∀x∈L,∀U∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,β i • coordinateToEuclidean (s.position q)∈U
  outside:∀x∉L,∃U∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,β i • coordinateToEuclidean (s.position q)∉U
  flat:IsFlatBlowdownPlane atlas n 1
  regularPlane:∀x:E3,inner ℝ x n=1→x∉P
  planeLeaf:∀x:E3,inner ℝ x n=1→atlas.leaf x={y:E3|inner ℝ y n=1}

theorem original_core_connectivity_or_actual_full_regular_offset_leaf (s:PaperSurface) (core:s.carrier)
    {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
    ∃(β:ℕ→ℝ)(n:E3),(∀i,0<β i) ∧ Tendsto β atTop (𝓝 0) ∧ ‖n‖=1 ∧ Nonempty (ActualRegularOffsetPlane s β n):=by
  intro X
  rcases original_core_connectivity_or_regular_entire_offset_plane_with_normals s core normal with connected|⟨R,p,n,unit,_,dp,_,grow,_,_,_,all⟩
  · exact Or.inl connected
  right
  let d:=fun i=>‖X (p i)‖
  let a:=fun i=>(d i)⁻¹
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  obtain ⟨k,P,L,l,inc,_,_,_,_,fine,sing,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a (fun i=>inv_pos.mpr (dp i)) sh
  have away(x:E3)(eq:inner ℝ x n=1):x∉P:=by
    intro bad
    obtain ⟨δ,pos,C,bound⟩:=(all x eq).1
    obtain ⟨i,hb,q,near,large⟩:=((inc.tendsto_atTop.eventually bound).and (sing x bad (ball x δ) (ball_mem_nhds _ pos) C)).exists
    exact large.not_ge (hb q near)
  have self:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  obtain ⟨_,nu,perp⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have flat:=A.flat_plane_of_original_normal_approximations fine reg hits outside (N ∘ X) nu perp unit ⟨n,away n self,self⟩ (by
    intro x eq ρ ε rp ep
    filter_upwards [fine (inc.tendsto_atTop.eventually ((all x eq).2 ρ ε rp ep))] with i hi
    obtain ⟨q,_,loc,angle⟩:=hi
    exact ⟨q,loc,angle⟩)
  refine ⟨a ∘ k,n,(fun i=>inv_pos.mpr (dp _)),sh.comp inc.tendsto_atTop,unit,⟨⟨P,L,l,A,fine,sing,reg,hits,outside,flat,away,?_⟩⟩⟩
  intro x eq
  have none:P∩{z:E3|inner ℝ z n=inner ℝ x n}=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨zs,zp⟩
    exact away z (zp.trans eq) zs
  have count:(P∩{z:E3|inner ℝ z n=inner ℝ x n}).Countable:=none ▸ countable_empty
  have xr:x∈L \ P:=⟨flat.2.1 eq,away x eq⟩
  have full:=raw_single_flat_leaf_fills_plane_of_preconnected fine A reg hits outside xr unit (flat.2.2.2 x xr eq)
    (isPathConnected_plane_sdiff_of_countable_slice unit count).isConnected.isPreconnected
  rw [full,eq]
  ext z
  exact ⟨fun h=>h.1,fun hz=>⟨hz,away z hz⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_actual_full_regular_offset_leaf
