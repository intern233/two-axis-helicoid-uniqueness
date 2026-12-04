import TwoAxisHelicoid.PaperArbitraryZoomDenseDiskEvents
import TwoAxisHelicoid.PaperActualSecondaryConcentrationPlaneAtlas
import TwoAxisHelicoid.PaperPhysicalAnnularDiagonalSelection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
set_option maxHeartbeats 800000
/-- At an arbitrary primary isolated-origin blow-down that cannot be filled, any
further positive magnifications and any eventual original sample constraints can
be retained together with a complete punctured secondary concentration leaf.
No growth or decay assumption is imposed on the magnification factors. -/
theorem raw_arbitrary_secondary_zooms_preserve_actual_concentration_plane
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,‖n‖=1 ∧ ∀R:ℕ→ℝ,(∀i,0<R i)→∀Good:ℕ→ℕ→Prop,(∀i,∀ᶠ j in (l:Filter ℕ),Good i j)→
      ∃k:ℕ→ℕ,StrictMono k ∧ (∀i,Good i (k i)) ∧
        let β:=fun i=>a (k i)/R i
        (∀i,0<β i) ∧ Tendsto β atTop (𝓝 0) ∧ originalScalesRegularConcentrationPlane s β n ∧
        ∀φ:ℕ→ℕ,StrictMono φ→∃ψ:ℕ→ℕ,StrictMono ψ ∧ Nonempty (ActualSecondaryConcentrationPlane s (β ∘ φ ∘ ψ) n):=by
  obtain ⟨n,T,un,_,zt,mass,fib,plane⟩:=raw_no_conformal_fill_forces_complete_parallel_concentration_planes s hs normal hS no finer shrinks A iso regular hits outside
  have planes(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.leaf y={z:E3|inner ℝ z n=0} \ P:=by
    simpa only [hy] using plane y (hy.symm ▸ zt) out
  have mult(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.HasUnboundedNormalFiber y:=(fib y out).mp (hy.symm ▸ zt)
  have sup(y:E3)(hy:inner ℝ y n=0):y∈L:=by
    apply actual_concentration_point_mem_limit finer outside
    rw [mass];change inner ℝ y n∈T;exact hy.symm ▸ zt
  have flat:=A.flat_plane_of_concentration_leaves iso un sup planes
  obtain ⟨nc,uN,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨g,perp,nz,dense⟩:=exists_dense_nonzero_equatorial_grid un
  refine ⟨n,un,?_⟩
  intro R rp Good good
  let z:=fun i=>R i • n
  have norm(i):‖z i‖=R i:=by change ‖R i • n‖=_;rw [norm_smul,Real.norm_of_nonneg (rp i).le,un,mul_one]
  let E:=fun i:ℕ=>1/((i:ℝ)+1)
  have ep(i:ℕ):0<E i:=by dsimp [E];positivity
  let Tests:=fun (i j:ℕ)=>Good i j ∧ a j/R i<E i ∧ secondaryScaleDiskRow s un i (a j/R i) ∧
    equatorialSecondaryNormalEvent s (N ∘ coordinateToEuclidean ∘ s.position) a n g i (z i) j
  have each(i:ℕ):∀ᶠ j in (l:Filter ℕ),Tests i j:=by
    have disks:=secondaryScaleDiskRow_eventually un (R:=R i)
      (fun v e ne ε pos k=>A.secondary_actual_disk_with_prescribed_zoom_and_width nc uN orth finer iso regular hits outside un planes mult e ne (R i) ε (rp i) pos k) i
    have normals:=A.equatorialSecondaryNormalEvent_eventually finer iso regular hits outside _ uN orth flat g perp nz i (z i)
    have bound:=finer (shrinks.eventually (gt_mem_nhds (mul_pos (ep i) (rp i))))
    filter_upwards [good i,bound,disks,normals] with j hg hb hd hn
    exact ⟨hg,(div_lt_iff₀ (rp i)).mpr hb,hd,hn⟩
  obtain ⟨k,inc,_,row⟩:=choose_increasing_original_sample finer (fun _ _ (_:Unit)=>True)
    (fun _=>Eventually.of_forall (fun _=>⟨(),trivial⟩)) Tests each
  let β:=fun i=>a (k i)/R i
  have bp(i):0<β i:=div_pos (A.positive _) (rp i)
  have small:Tendsto β atTop (𝓝 0):=squeeze_zero (fun i=>(bp i).le) (fun i=>(row i).1.2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have geom:=shrinking_dense_disk_rows_force_entire_concentration_plane s un bp small (fun i=>(row i).1.2.2.1)
  have mark₀:=selected_secondary_events_recover_normals dense (fun i=>(norm i).symm ▸ rp i) (fun i=>(row i).1.2.2.2)
  have marks:originalScalesRecoverPlaneNormals s (N ∘ coordinateToEuclidean ∘ s.position) β n:=by simpa only [norm,β] using mark₀
  refine ⟨k,inc,fun i=>(row i).1.1,bp,small,geom,?_⟩
  intro φ fi
  exact extract_actual_secondary_concentration_plane s (fun i=>bp (φ i)) (small.comp fi.tendsto_atTop) un (geom.subsequence fi) nc uN orth
    (fun x hx ρ ε rp ep=>fi.tendsto_atTop.eventually (marks x hx ρ ε rp ep))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_arbitrary_secondary_zooms_preserve_actual_concentration_plane
