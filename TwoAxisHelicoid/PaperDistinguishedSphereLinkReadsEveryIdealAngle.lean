import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Every radial ray of the actual finite-modulus end hits the boundary of the
distinguished component of every sufficiently large physical ball. -/
theorem distinguished_original_ball_frontier_reads_all_ideal_angles
    {M:Type*} [TopologicalSpace M] [PathConnectedSpace M] [LocallyConnectedSpace M]
    (X:M→E3) (proper:IsProperMap X) (core:M)
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rr:r<R)
    (compact:IsCompact d.sourceᶜ) (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃B>0,∀b:ℝ,B≤b→let U:=connectedComponentIn (X ⁻¹' ball 0 b) core
      frontier U⊆d.source ∧ ∀u:ℂ,‖u‖=r→∃p∈frontier U,∃t:ℝ,1<t ∧ d p=t • u:=by
  let m:ℝ:=(r+R)/2
  have rm:r < m:=by dsimp [m];linarith
  have mR:m<R:=by dsimp [m];linarith
  have circle:sphere (0:ℂ) m⊆d.target:=by
    intro z hz
    rw [target]
    change r<‖z‖ ∧ ‖z‖<R
    rw [mem_sphere_zero_iff_norm.mp hz];exact ⟨rm,mR⟩
  have ck: IsCompact (d.symm '' sphere (0:ℂ) m):=(isCompact_sphere _ _).image_of_continuousOn (d.continuousOn_symm.mono circle)
  obtain ⟨B,bp,big⟩:=compact_set_eventually_in_distinguished_ball_component X proper.continuous core (compact.union ck)
  refine ⟨B,bp,?_⟩
  intro b bb U
  have contain:=big b bb
  have op:IsOpen U:=(isOpen_ball.preimage proper.continuous).connectedComponentIn
  have inj:frontier U⊆d.source:=by
    intro p hp
    by_contra miss
    exact (show p∉U from (op.frontier_eq ▸ hp).2) (contain (Or.inl miss))
  refine ⟨inj,?_⟩
  intro u un
  let Z:ℝ→ℂ:=fun a=>(a/r) • u
  let I:=Ioc r m
  have zn(a:ℝ)(ap:0≤a):‖Z a‖=a:=by
    change ‖(a/r) • u‖=a
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg ap rp.le),un,div_mul_cancel₀ _ rp.ne']
  have zt:MapsTo Z I d.target:=by
    intro a ha
    rw [target]
    have az:‖Z a‖=a:=zn a (rp.trans ha.1).le
    change r<‖Z a‖ ∧ ‖Z a‖<R
    rw [az];exact ⟨ha.1,ha.2.trans_lt mR⟩
  let J:=(d.symm ∘ Z) '' I
  have cont:Continuous Z:=(continuous_id.div_const r).smul continuous_const
  have jc:IsPreconnected J:=isPreconnected_Ioc.image _ (d.continuousOn_symm.comp cont.continuousOn zt)
  have meets:(J∩U).Nonempty:=by
    refine ⟨d.symm (Z m),⟨m,⟨rm,le_rfl⟩,rfl⟩,contain (Or.inr ⟨Z m,?_,rfl⟩)⟩
    exact mem_sphere_zero_iff_norm.mpr (zn m (rp.trans rm).le)
  obtain ⟨δ,rd,avoid⟩:=escape (X ⁻¹' closedBall 0 b) (proper.isCompact_preimage (isCompact_closedBall _ _))
  let a:ℝ:=(r+min m δ)/2
  have amin:r < min m δ:=lt_min rm rd
  have ra:r<a:=by dsimp [a];linarith only [amin]
  have av:a < min m δ:=by dsimp [a];linarith only [amin]
  have out:d.symm (Z a)∉U:=fun h=>avoid _ (by rw [zn _ (rp.trans ra).le];exact ra)
    (by rw [zn _ (rp.trans ra).le];exact av.trans_le (min_le_right _ _))
    (ball_subset_closedBall (connectedComponentIn_subset (X ⁻¹' ball 0 b) core h))
  obtain ⟨p,hp,hj⟩:(frontier U∩J).Nonempty:=by
    by_contra no
    have sub:J⊆U:=jc.subset_of_closure_inter_subset op meets (by
      intro p hp
      by_contra miss
      exact no ⟨p,(op.frontier_eq).symm ▸ ⟨hp.1,miss⟩,hp.2⟩)
    exact out (sub ⟨a,⟨ra,(av.trans_le (min_le_left _ _)).le⟩,rfl⟩)
  obtain ⟨t,ht,rfl⟩:=hj
  exact ⟨_,hp,t/r,(one_lt_div rp).mpr ht.1,d.right_inv (zt ht)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinguished_original_ball_frontier_reads_all_ideal_angles
