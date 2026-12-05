import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
import TwoAxisHelicoid.PaperEachFixedSecondarySpatialWindowAtANonzeroPrimaryLimitEventuallyClearsEveryFixedOriginalCoreWithExactDistanceScaling
import TwoAxisHelicoid.PaperEveryGenuineSecondarySingularPlaneGivesAUniformOneSidedCurvatureEstimateForAllOriginalSheetsInTheFullConeExteriorToItsUniquePuncture
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem one_universal_fraction_of_each_remote_secondary_singularity_ball_captures_all_original_material_marks_in_one_component_of_the_larger_ball
    : ∃d>0,∀(s:PaperSurface){l:Filter ℕ}{a t:ℕ→ℝ}{o:ℕ→E3}{w:E3},
    (∀i,0<a i) → (∀i,0<t i) → Tendsto a l (𝓝 0) → Tendsto t l (𝓝 0) →
    w≠0 → Tendsto o l (𝓝 w) → ∀{x:E3},x∈ActualSecondaryCurvatureConcentrations s a t o l →
    ∀{ε:ℝ},0<ε →
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    ∀ᶠ i in l,∀u v:s.carrier,Z i u∈ball x (d*ε) → Z i v∈ball x (d*ε) → JoinedIn ((Z i) ⁻¹' ball x ε) u v := by
  obtain ⟨P,pp,all⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  let d:=1/(16*(P+1))
  have dp:0<d:=by dsimp only [d];positivity
  refine ⟨d,dp,?_⟩
  intro s l a t o w ap tp az tz nz ow x xs ε ep X Z
  let _:LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ s.carrier
  obtain ⟨B,_,capture⟩:=all s
  let c:=fun i=>o i+t i • x
  let ρ:=ε/(4*(P+1))
  have rp:0<ρ:=div_pos ep (by positivity)
  have εroom:ρ*(4*(P+1))=ε:=div_mul_cancel₀ _ (by positivity)
  obtain ⟨eq,ds,far⟩:=every_fixed_secondary_window_at_a_nonzero_primary_limit_has_exact_relative_scaling_and_eventually_clears_the_genus_core (coordinateToEuclidean ∘ s.position) tp az tz nz ow x
  change ∀i q,X i q-c i=t i • (Z i q-x) at eq
  have same:d*ε=ρ/4:=by dsimp only [ρ,d];field_simp;ring
  rw [same]
  filter_upwards [far B (P*ρ+ρ),xs (ρ/4) (by positivity) (1/ρ)] with i clear ⟨p,pz,high⟩
  change dist (Z i p) x<ρ/4 at pz
  have cp:dist (X i p) (c i)=t i*dist (Z i p) x:=ds i p
  have prox(q:s.carrier):dist (X i q) (X i p)=t i*dist (Z i q) (Z i p):=by
    have h:X i q-X i p=(X i q-c i)-(X i p-c i):=(sub_sub_sub_cancel_right _ _ _).symm
    rw [eq i q,eq i p,←smul_sub (t i) (Z i q-x) (Z i p-x),sub_sub_sub_cancel_right] at h
    rw [dist_eq_norm,h,norm_smul,Real.norm_of_nonneg (tp i).le,dist_eq_norm]
  have cap:a i*B+P*(t i*ρ)≤‖X i p‖:=by
    have tri:=dist_triangle (c i) (X i p) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (c i),cp] at tri
    change a i*B+t i*(P*ρ+ρ)≤‖c i‖ at clear
    have small:=mul_lt_mul_of_pos_left pz (tp i)
    linarith only [tri,clear,small,mul_pos (tp i) rp,show t i*(P*ρ+ρ)=P*(t i*ρ)+t i*ρ by ring,show t i*(ρ/4)=t i*ρ/4 by ring]
  have curvature:1≤(t i*ρ)*surfaceCurvatureScale (fun q=>a i • s.position q) p:=by
    have v:1<(t i*surfaceCurvatureScale (fun q=>a i • s.position q) p)*ρ:=(div_lt_iff₀ rp).mp high
    linarith only [v,show (t i*surfaceCurvatureScale (fun q=>a i • s.position q) p)*ρ=(t i*ρ)*surfaceCurvatureScale (fun q=>a i • s.position q) p by ring]
  let V:=(X i) ⁻¹' ball (X i p) (P*(t i*ρ))
  let C:=connectedComponentIn V p
  have cX:Continuous (X i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  have op:IsOpen V:=isOpen_ball.preimage cX
  have pin:p∈V:=mem_ball_self (mul_pos pp (mul_pos (tp i) rp))
  have pc:IsPathConnected C:=(op.connectedComponentIn.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr pin)
  have inc:C⊆(Z i) ⁻¹' ball x ε:=by
    intro q hq
    have near:dist (X i q) (X i p)<P*(t i*ρ):=connectedComponentIn_subset V p hq
    rw [prox] at near
    have close:dist (Z i q) (Z i p)<P*ρ:=(mul_lt_mul_iff_right₀ (tp i)).mp (near.trans_eq (by ring))
    exact mem_ball.mpr ((dist_triangle _ (Z i p) x).trans_lt (by nlinarith only [close,pz,εroom,mul_pos pp rp,rp]))
  have inside(q:s.carrier)(qn:Z i q∈ball x (ρ/4)):q∈C:=by
    apply capture (a i) (ap i) (t i*ρ) (mul_pos (tp i) rp) p cap curvature
    change dist (X i q) (X i p)<t i*ρ
    rw [prox]
    apply (mul_lt_mul_iff_right₀ (tp i)).mpr
    have tri:=dist_triangle (Z i q) x (Z i p)
    rw [dist_comm x] at tri
    linarith only [tri,mem_ball.mp qn,pz,rp]
  intro u v hu hv
  exact (pc.joinedIn u (inside u hu) v (inside v hv)).mono inc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_universal_fraction_of_each_remote_secondary_singularity_ball_captures_all_original_material_marks_in_one_component_of_the_larger_ball
