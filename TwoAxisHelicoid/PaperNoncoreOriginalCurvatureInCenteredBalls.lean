import TwoAxisHelicoid.PaperMarkedSubcutsInsideOriginalDisk
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- All noncore pieces that penetrate a fixed small fraction of a large
centered ball obey a universal curvature estimate at the outer ball scale.
The genus-carrying piece can have arbitrary curvature. -/
theorem original_noncore_pieces_have_universal_center_curvature:
    ∃ε C:ℝ,0<ε ∧ 0<C ∧ ∀(s:PaperSurface)(core:s.carrier),
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀R:ℝ,B≤R→∀p:s.carrier,‖X p‖<ε*R→
      p∉connectedComponentIn (X ⁻¹' ball 0 R) core→surfaceCurvatureScale s.position p≤C/R:=by
  obtain ⟨k,A,kp,ks,ap,est⟩:=two_near_pieces_control_marked_disk_curvature paper_unconditional_one_sided_disk_estimate
  let C:=4*A+16
  have cp:0<C:=by dsimp [C];linarith
  refine ⟨k/C,C,div_pos kp cp,cp,?_⟩
  intro s core X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨T,tp,classify⟩:=original_centered_ball_has_only_one_possible_nondisk_component s core
  let B:=max (2*T) ((‖X core‖+1)/(k/C))
  have bp:0<B:=(mul_pos (by norm_num : (0:ℝ)<2) tp).trans_le (le_max_left _ _)
  refine ⟨B,bp,?_⟩
  intro R large p pin separate
  have rp:0<R:=bp.trans_le large
  let r:=R/C
  have rpos:0<r:=div_pos rp cp
  have scale:r*C=R:=div_mul_cancel₀ _ cp.ne'
  have ar:A*r<R/2:=by
    change r*(4*A+16)=R at scale
    nlinarith only [scale,rpos,mul_pos rpos (zero_lt_one.trans ap)]
  have four:4*r<R/2:=by
    change r*(4*A+16)=R at scale
    nlinarith only [scale,rpos,mul_pos rpos (zero_lt_one.trans ap)]
  have kt:k*r<R/2:=(mul_le_mul_of_nonneg_right (show k≤4 by linarith only [ks]) rpos.le).trans_lt four
  have peq:k/C*R=k*r:=by dsimp [r];ring
  have pin':X p∈ball 0 (k*r):=by rw [mem_ball,dist_zero_right,←peq];exact pin
  have cin:X core∈ball 0 (k*r):=by
    have h:=((div_le_iff₀ (div_pos kp cp)).mp ((le_max_right _ _).trans large))
    rw [mem_ball,dist_zero_right,←peq]
    linarith only [h,mul_comm R (k/C)]
  obtain ⟨t,lim,tr⟩:=minimal_surface_exists_regular_radius s.regular_charts s.minimal 0 (half_pos rp).le (half_lt_self rp)
  have tlarge:T≤t:=by linarith only [(le_max_left (2*T) ((‖X core‖+1)/(k/C))).trans large,lim.1]
  have ip:X p∈ball 0 t:=ball_subset_ball (kt.trans lim.1).le pin'
  have ic:X core∈ball 0 t:=ball_subset_ball (kt.trans lim.1).le cin
  have ncore:p∉connectedComponentIn (X ⁻¹' ball 0 t) core:=fun h=>separate (connectedComponentIn_mono core (preimage_mono (ball_subset_ball lim.2.le)) h)
  have sep:core∉connectedComponentIn (X ⁻¹' ball 0 t) p:=by
    intro h
    apply ncore
    rw [←connectedComponentIn_eq h]
    exact mem_connectedComponentIn ip
  obtain ⟨disk,edge,cap⟩:=classify t tlarge p ip ncore
  have cut:regularDiskCutAtPoint s.position 0 t p:=⟨tr,fun _=>⟨edge,cap tr⟩⟩
  have subcuts(d:E3)(hd:d∈ball (0:E3) r):∃ρ∈Ioo (2*r) (3*r),regularDiskCutAtPoint s.position d ρ p:=by
    obtain ⟨ρ,bnds,trans⟩:=minimal_surface_exists_regular_radius s.regular_charts s.minimal d (by positivity : 0≤2*r) (by linarith : 2*r<3*r)
    have dn:‖d‖<r:=by simpa only [mem_ball,dist_zero_right] using hd
    have buffer:‖d‖+ρ<t:=by linarith only [dn,bnds.2,four,lim.1]
    exact ⟨ρ,bnds,original_disk_component_gives_marked_regular_subcuts s p disk ((by positivity : 0<2*r).trans bnds.1) buffer trans⟩
  have b:=est s.closedEmbedding s.regular_charts s.minimal rpos (ar.trans lim.1) cut pin' cin sep (fun _ _=>PathConnectedSpace.joined _ _) subcuts
  simpa only [r,inv_div] using b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_noncore_pieces_have_universal_center_curvature

