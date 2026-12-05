import TwoAxisHelicoid.PaperConvergingRadialTangentPlanes
import TwoAxisHelicoid.PaperNearestComponentTangentDisksInMovingPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
theorem original_core_connectivity_or_entire_material_offset_plane
    (s:PaperSurface) (core:s.carrier) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
    ∃(R:ℕ→ℝ)(p:ℕ→s.carrier)(n:E3),let d:=fun i=>‖X (p i)‖
      let V:=fun i=>connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)
      ‖n‖=1 ∧ (∀i,0<R i) ∧ (∀i,0<d i) ∧ Tendsto R atTop atTop ∧ Tendsto d atTop atTop ∧
      Tendsto (fun i=>d i/R i) atTop (𝓝 0) ∧
      (∀i,p i∉connectedComponentIn (X ⁻¹' ball 0 (R i)) core) ∧
      (∀i q,q∈V i→d i≤‖X q‖) ∧
      ∀x:E3,inner ℝ x n=1→∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∃q∈V i,dist ((d i)⁻¹ • X q) x<η:=by
  intro X
  rcases original_core_connectivity_or_deep_radial_minima s core with done|⟨R,p,rp,grow,miss,high,ratio,minimum,critical⟩
  · exact Or.inl done
  right
  let d:=fun i=>‖X (p i)‖
  let v:=fun i=>(d i)⁻¹ • X (p i)
  obtain ⟨K,pos⟩:=eventually_atTop.mp (high.eventually_gt_atTop 0)
  let f:=fun i:ℕ=>i+K
  have sf:StrictMono f:=fun i j hj=>Nat.add_lt_add_right hj K
  have ip(i:ℕ):0<d (f i):=pos (f i) (Nat.le_add_left _ _)
  have un(i:ℕ):‖v (f i)‖=1:=by
    dsimp only [v];rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (ip _).le)]
    change (d (f i))⁻¹*d (f i)=1
    exact inv_mul_cancel₀ (ip _).ne'
  obtain ⟨n,ns,k,sk,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq (fun i=>mem_sphere_zero_iff_norm.mpr (un i))
  let h:=f ∘ k
  have inc:StrictMono h:=sf.comp sk
  let V:=fun i=>connectedComponentIn (X ⁻¹' ball 0 (R (h i))) (p (h i))
  refine ⟨R ∘ h,p ∘ h,n,mem_sphere_zero_iff_norm.mp ns,(fun i=>rp (h i)),(fun i=>ip (k i)),
    grow.comp inc.tendsto_atTop,high.comp inc.tendsto_atTop,ratio.comp inc.tendsto_atTop,
    (fun i=>miss (h i)),(fun i=>minimum (h i)),?_⟩
  apply converging_radial_tangent_disks_fill_offset_plane (fun i q=>(d (h i))⁻¹ • X q) V (v ∘ h) cv (.of_forall fun i=>un (k i))
  intro T tp η ep
  have charts:=actual_deep_ball_minima_carry_moving_tangent_disks s core normal R p grow miss high ratio critical T tp η ep
  filter_upwards [inc.tendsto_atTop.eventually charts] with i hi
  obtain ⟨g,_,_,hg⟩:=hi
  intro u hu tang
  obtain ⟨same,near,_⟩:=hg u hu tang
  exact ⟨g u,same,near⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_entire_material_offset_plane
