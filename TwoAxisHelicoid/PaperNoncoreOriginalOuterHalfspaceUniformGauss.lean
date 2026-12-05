import TwoAxisHelicoid.PaperAllOuterMaterialGaussNormalsAlongFullSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace
/-- On the noncore branch the same chosen physical scales give uniform
convergence of all actual Gauss lines in every compact subset of the closed
outer halfspace. The estimates apply at the offset plane as well. -/
theorem original_core_connectivity_or_all_outer_material_gauss_lines_converge
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(R:ℕ→ℝ)(p:ℕ→s.carrier)(n:E3),let d:=fun i=>‖X (p i)‖
        let V:=fun i=>connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)
        ‖n‖=1 ∧ (∀i,0<R i) ∧ (∀i,0<d i) ∧ Tendsto R atTop atTop ∧ Tendsto d atTop atTop ∧
        Tendsto (fun i=>d i/R i) atTop (𝓝 0) ∧ (∀i,p i∉connectedComponentIn (X ⁻¹' ball 0 (R i)) core) ∧
        (∀i q,q∈V i→d i≤‖X q‖) ∧
        (∀x:E3,inner ℝ x n=1→∀ρ:ℝ,0<ρ→∀ᶠ i in atTop,∃q∈V i,dist ((d i)⁻¹ • X q) x<ρ) ∧
        (∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i in atTop,∀q:s.carrier,
          dist ((d i)⁻¹ • X q) x<r→surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q<η) ∧
        (∀K:Set E3,IsCompact K→(∀x∈K,1≤ inner ℝ x n)→∀ε>0,∀ᶠ i:ℕ in atTop,∀q:s.carrier,
          (d i)⁻¹ • X q∈K→‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε):=by
  intro X
  rcases original_core_connectivity_or_regular_offset_plane_and_flat_open_halfspace s core normal with done|⟨R,p,n,unit,rp,dp,rg,dg,ratio,miss,minimal,all,cap⟩
  · exact Or.inl done
  right
  let d:=fun i=>‖X (p i)‖
  refine ⟨R,p,n,unit,rp,dp,rg,dg,ratio,miss,minimal,?_,cap,?_⟩
  · intro x onPlane ρ pos
    filter_upwards [(all x onPlane).2 ρ 1 pos zero_lt_one] with i h
    obtain ⟨q,qv,near,_⟩:=h;exact ⟨q,qv,near⟩
  · apply physical_outer_cap_forces_full_sequence_uniform_gauss_direction s normal (fun i=>(d i)⁻¹)
      (fun i=>inv_pos.mpr (dp i)) (tendsto_inv_atTop_zero.comp dg) unit _ cap
    intro x plane
    refine ⟨(all x plane).1,?_⟩
    intro ρ ε pp ep
    filter_upwards [(all x plane).2 ρ ε pp ep] with i h
    obtain ⟨q,_,near,mark⟩:=h;exact ⟨q,near,mark⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_all_outer_material_gauss_lines_converge
