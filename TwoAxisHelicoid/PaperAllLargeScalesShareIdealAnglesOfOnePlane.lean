import TwoAxisHelicoid.PaperPrescribedCollarCommonCentralPlane
import TwoAxisHelicoid.PaperSimultaneousIdealArcMassOnCompactSets
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal Manifold ContDiff
/-- On the original physical surface, at every sufficiently large dilation
length there is a center plane on which every ball in a prescribed bounded
region has arbitrarily large normalized area from every prescribed angular
window. All centers and ideal angles are simultaneous at each scale. -/
theorem prescribed_end_collar_has_all_angles_over_one_plane_at_every_large_length
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (j:s.carrier≃ₜM) (jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ) (atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (H:ℝ) {ε η:ℝ} (ep:0<ε) (hp:0<η) (B:ℝ≥0∞) (finite:B<⊤):
    ∃δ>0,∀b:ℝ,0<b→b<δ→∃n:E3,‖n‖=1 ∧ ∀x:E3,‖x‖≤H→inner ℝ n x=0→∀u:ℂ,‖u‖=r→
      B < (ENNReal.ofReal b)^2*s.physicalRiemannianArea
        ({q|j q∈d.source ∧ d (j q)∈ball u η} ∩
          (fun q=>b • coordinateToEuclidean (s.position q)) ⁻¹' ball x ε):=by
  let T:=fun V:Set ℂ=>{q:s.carrier|j q∈d.source ∧ d (j q)∈V}
  let good:=fun b:ℝ=>∃n:E3,‖n‖=1 ∧ ∀x:E3,‖x‖≤H→inner ℝ n x=0→∀u:ℂ,‖u‖=r→
    B<s.rescaledAreaFrom (T (ball u η)) (fun _=>b) 0 (ball x ε)
  change ∃δ>0,∀b:ℝ,0<b→b<δ→ good b
  by_contra! fail
  let e:=fun i:ℕ=>1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i:=by dsimp [e];positivity
  choose a pos small bad using fun i:ℕ=>fail (e i) (ep' i)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(pos i).le) (fun i=>(small i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,P,L,l,mono,_,_,origin,_,finer,blowup,reg,hits,outside,⟨A⟩,_⟩:=
      paper_raw_blowdown_regular_atlas s a pos sh
  obtain ⟨n,unit,each⟩:=prescribed_collar_all_ideal_angles_share_central_plane_of_arbitrary_blowdown
    s hs normal hS j jp d rp rr atlas target cofinal core atR finer (sh.comp mono.tendsto_atTop) A origin blowup reg hits outside
  let K:=closedBall (0:E3) H ∩ {x:E3|inner ℝ n x=0}
  let J:=sphere (0:ℂ) r
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_eq (innerSL ℝ n).continuous continuous_const)
  have cj:IsCompact J:=isCompact_sphere _ _
  have together:=compact_angle_and_position_windows_simultaneously_have_large_mass s T
    (fun _ _ sub q h=>⟨h.1,sub h.2⟩) (a ∘ φ) (l:Filter ℕ) ck cj
    (fun x hx u hu=>by
      obtain ⟨_,_,_,_,_,_,_,center⟩:=each u (mem_sphere_zero_iff_norm.mp hu)
      exact center x hx.2) ep hp B finite
  obtain ⟨i,all⟩:=together.exists
  apply bad (φ i)
  refine ⟨n,unit,?_⟩
  intro x normx orth u normu
  exact all x ⟨mem_closedBall_zero_iff.mpr normx,orth⟩ u (mem_sphere_zero_iff_norm.mpr normu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.prescribed_end_collar_has_all_angles_over_one_plane_at_every_large_length
