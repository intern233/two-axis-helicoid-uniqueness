import TwoAxisHelicoid.PaperOneMaterialLabelPersistsOnOriginalSubdisk
import TwoAxisHelicoid.PaperActualIdealAreaSaturatesLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff
/-- One actual material sample realizing a given round-end label over a
regular point suffices: that label persists over the whole closure of its
leaf with the same ultrafilter. This applies to finite or infinite sheet
multiplicity and includes singular points of the leaf closure. -/
theorem every_single_material_label_propagates_to_the_whole_closed_regular_leaf
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (zero:(0:E3)∈P)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {x:E3}(xr:x∈L\P){u:ℂ}
    (first:u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) x):
    ∀y∈closure (A.leaf x),u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) y:=by
  let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let D:=d ∘ j
  have seed:Nonempty s.carrier:=by obtain ⟨q,_⟩:=first;exact ⟨q 0⟩
  let _:=seed
  let B:Set E3:={v|u∈materialLimitFiber l Z D v}
  have closed:IsClosed B:=material_limit_centers_at_a_fixed_label_closed l finer Z D u
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeaf_pathConnected xr
  let T:Set (IntrinsicBlowdownLeaf A x):={q|q.position∈B}
  have closedT:IsClosed T:=closed.preimage (A.intrinsicLeaf_position_continuous xr)
  have opened:IsOpen T:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v init
    obtain ⟨q,cv,lv⟩:=init
    have reg:=A.leaf_subset_regular xr v.mem_leaf
    obtain ⟨V,nb,h,bdd⟩:=regular v.position reg.2
    obtain ⟨Q,base,qc⟩:=paper_regular_limit_patch_along_ultrafilter s l finer a A.positive q cv nb h bdd (hits v.position reg.1) outside
    have at0:Tendsto (fun i=>D (Q.parameter i 0)) (l:Filter ℕ) (𝓝 u):=
      lv.congr' (base.mono fun i hi=>congrArg D hi.symm)
    have nz:v.position≠0:=fun e=>reg.2 (e ▸ zero)
    obtain ⟨ρ,rp,ctrl⟩:=regular_blowdown_ball_components_retain_ideal_angle s hs j jp normal hS d hd core rp target lim A.positive shr nz ⟨V,nb,h,finer bdd⟩
    obtain ⟨δ,dp,small,marked⟩:=actual_centered_patch_carries_one_material_ideal_label_on_subdisk Q qc at0 rp
      (fun ε ep=>(ctrl ρ rp le_rfl ε ep).mono fun i hi p hp b hb=>(hi p hp b hb).2)
    obtain ⟨t,tp,tr,_,inside⟩:=A.leaf_contains_patch_nbhd xr v.mem_leaf Q
    let b:=min t δ
    have bp:0<b:=lt_min tp dp
    have sub:ball (0:ℂ) b⊆ball 0 (1/4096):=ball_subset_ball ((min_le_left _ _).trans tr)
    have op:=A.intrinsicLeaf_open_patch xr Q (isOpen_ball (x:=(0:ℂ)) (ε:=b)) sub
      (fun z hz=>(inside z (ball_subset_ball (min_le_left _ _) hz)).1)
    apply mem_of_superset (op.mem_nhds (show v∈_ from ⟨0,mem_ball_self bp,Q.center⟩))
    rintro w ⟨b₁,hb,eq⟩
    change u∈materialLimitFiber l Z D w.position
    rw [←eq];exact marked b₁ (ball_subset_ball (min_le_right _ _) hb)
  have all:T=univ:=(show IsClopen T from ⟨closedT,opened⟩).eq_univ ⟨⟨x,A.mem_leaf_self x⟩,first⟩
  apply closure_minimal _ closed
  intro y hy
  exact (show (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)∈T from all ▸ mem_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_single_material_label_propagates_to_the_whole_closed_regular_leaf
