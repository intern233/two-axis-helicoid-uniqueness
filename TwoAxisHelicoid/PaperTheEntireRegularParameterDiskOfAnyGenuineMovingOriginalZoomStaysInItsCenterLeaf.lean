import TwoAxisHelicoid.PaperEveryGenuineMaterialCenteredSecondaryZoomCarriesARegularMinimalLeafAtlasOnItsActualSpaceTraceOffExactlyItsTrueCurvatureConcentrations
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
/-- The entire possibly unnormalized parameter disk is on the same
genuine intrinsic leaf, provided that the disk misses the true singular set. -/
theorem SecondaryBlowdownAtlas.the_entire_regular_parameter_disk_of_a_true_centered_limit_disk_stays_in_the_leaf_through_its_center
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:SecondaryBlowdownAtlas s q b l S L){x:E3}(G:CenteredOriginalLimitDisk s q b l)
    (center:coordinateToEuclidean (G.position 0)∈A.leaf x)
    (regular:∀z∈ball (0:ℂ) G.radius,coordinateToEuclidean (G.position z)∈L\S):
    ∀z∈ball (0:ℂ) G.radius,coordinateToEuclidean (G.position z)∈A.leaf x:=by
  let R:ℝ:=4096*G.radius
  have rp:0<R:=mul_pos (by norm_num) G.positive
  let c:ℂ:=R
  let T:ℂ→L[ℂ]ℂ:=c • ContinuousLinearMap.id ℂ ℂ
  have nz:c≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have inj:Injective T:=by intro v u eq;exact mul_left_cancel₀ nz (show c*v=c*u from eq)
  let E:ℂ≃L[ℂ]ℂ:=(LinearEquiv.ofBijective T.toLinearMap ⟨inj,LinearMap.surjective_of_injective (f:=T.toLinearMap) inj⟩).toContinuousLinearEquiv
  have normE(z:ℂ):‖E z‖=R*‖z‖:=by
    change ‖c*z‖=_
    rw [norm_mul,show ‖c‖=R from (Complex.norm_real _).trans (Real.norm_of_nonneg rp.le)]
  have iv(z:ℂ):z∈ball (0:ℂ) (1/4096) ↔ E z∈ball (0:ℂ) G.radius:=by
    simp only [mem_ball_zero_iff,normE]
    have eq:R*(1/4096)=G.radius:=by dsimp only [R];ring
    exact eq ▸ (mul_lt_mul_iff_right₀ rp).symm
  let P:SecondaryRegularPatch s q b l L (coordinateToEuclidean (G.position 0)):=⟨G,E,fun v hv=>(iv v).mp hv,rfl,fun v hv=>(regular v hv).1⟩
  have full:=A.leaf_patch_connected_stays_in_leaf center P isOpen_ball (convex_ball (0:ℂ) (1/4096)).isPreconnected (Metric.mem_ball_self (by norm_num:0<(1:ℝ)/4096)) Subset.rfl (fun z hz=>regular (E z) ((iv z).mp hz))
  intro z hz
  have h: E.symm z∈ball (0:ℂ) (1/4096):=(iv _).mpr (by rwa [E.apply_symm_apply])
  simpa only [P,SecondaryRegularPatch.position,Function.comp_apply,E.apply_symm_apply] using full (E.symm z) h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.the_entire_regular_parameter_disk_of_a_true_centered_limit_disk_stays_in_the_leaf_through_its_center
