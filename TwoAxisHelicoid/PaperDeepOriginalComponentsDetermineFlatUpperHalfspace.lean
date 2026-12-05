import TwoAxisHelicoid.PaperCurvatureTransferAcrossMovingHalfspaces
import TwoAxisHelicoid.PaperCurvatureTendsToZeroOnFarSideOfGraphDisk
import TwoAxisHelicoid.PaperNormalWitnessesFromActualTangentDisks
import TwoAxisHelicoid.PaperMarkedComponentControlsAllNearbyCurvature
import TwoAxisHelicoid.PaperNearestComponentTangentDisksInMovingPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
theorem original_core_connectivity_or_regular_offset_plane_and_flat_open_halfspace
    (s:PaperSurface) (core:s.carrier) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
    ∃(R:ℕ→ℝ)(p:ℕ→s.carrier)(n:E3),let d:=fun i=>‖X (p i)‖
      let V:=fun i=>connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)
      ‖n‖=1 ∧ (∀i,0<R i) ∧ (∀i,0<d i) ∧ Tendsto R atTop atTop ∧ Tendsto d atTop atTop ∧
      Tendsto (fun i=>d i/R i) atTop (𝓝 0) ∧
      (∀i,p i∉connectedComponentIn (X ⁻¹' ball 0 (R i)) core) ∧
      (∀i q,q∈V i→d i≤‖X q‖) ∧
      (∀x:E3,inner ℝ x n=1→
        (∃δ>0,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,dist ((d i)⁻¹ • X q) x<δ→surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q≤C) ∧
        (∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ i:ℕ in atTop,∃q∈V i,dist ((d i)⁻¹ • X q) x<ρ ∧ (‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε))) ∧
      (∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,dist ((d i)⁻¹ • X q) x<r→surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q<η):=by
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
    (fun i=>miss (h i)),(fun i=>minimum (h i)),?_,?_⟩
  swap
  · apply physical_curvature_locally_vanishes_above_limit_plane (fun i q=>(d (h i))⁻¹ • X q) (fun i q=>surfaceCurvatureScale (fun w=>(d (h i))⁻¹ • s.position w) q) (v ∘ h) (mem_sphere_zero_iff_norm.mp ns) cv
    intro A δ η ap ep hp
    exact inc.tendsto_atTop.eventually (true_deep_minima_force_flatness_on_every_outer_cap s core normal R p rp grow miss high ratio critical A δ η ap ep hp)
  have moving(T:ℝ)(tp:0<T)(η:ℝ)(ep:0<η):∀ᶠ i in atTop,∀u:E3,‖u‖<T→inner ℝ u (v (h i))=0→
      ∃q∈V i,dist ((d (h i))⁻¹ • X q) (v (h i)+u)<η ∧ ‖N (X q)-N (X (p (h i)))‖<η:=by
    have charts:=actual_deep_ball_minima_carry_moving_tangent_disks s core normal R p grow miss high ratio critical T tp η ep
    filter_upwards [inc.tendsto_atTop.eventually charts] with i hi
    obtain ⟨g,_,_,hg⟩:=hi
    intro u hu tang
    exact ⟨g u,hg u hu tang⟩
  have signs(i:ℕ):N (X (p (h i)))=v (h i) ∨ N (X (p (h i)))= -v (h i):=
    (original_radial_critical_point_has_radial_normal s normal _ (ip (k i)) (critical _)).2
  have both:=converging_radial_disks_give_joint_position_and_normal_witnesses
      (fun i q=>(d (h i))⁻¹ • X q) V (N ∘ X) (v ∘ h) (fun i=>N (X (p (h i)))) cv
      (.of_forall fun i=>un (k i)) (.of_forall signs) moving
  intro x eq
  refine ⟨?_,both x eq⟩
  have xn:x≠0:=by rintro rfl;norm_num at eq
  apply one_deep_component_mark_controls_all_nearby_original_curvature s core (R ∘ h) (d ∘ h) (p ∘ h)
    (fun i=>ip (k i)) (fun i=>rp _) (grow.comp inc.tendsto_atTop) (high.comp inc.tendsto_atTop)
    (ratio.comp inc.tendsto_atTop) (fun i=>miss _) x xn
  intro η ep
  filter_upwards [both x eq η 1 ep zero_lt_one] with i hi
  obtain ⟨q,hq,hit,_⟩:=hi
  exact ⟨q,hq,hit⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_regular_offset_plane_and_flat_open_halfspace
