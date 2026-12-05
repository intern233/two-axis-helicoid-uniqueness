import TwoAxisHelicoid.PaperEachSufficientlyShallowNonflatExteriorPrimarySeedAdmitsASameLeafLogarithmicPatchOfAnyDesiredAngularWidthWhoseNextRadialCenterImprovesTheRelativeHeightByAUniformFactor
set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem every_fixed_sufficiently_shallow_nonflat_primary_seed_carries_an_infinite_chain_of_genuine_same_leaf_logarithmic_patches_with_exact_radial_centers_and_square_root_height_growth
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L:ℝ,0<L ∧ ∀V:ℝ,0<V → ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℕ→ℂ→E3,G 0 0=y ∧ (∀j,G (j+1) 0=G j (L:ℂ)) ∧
        ∀j,ContinuousOn (G j) (closedBall 0 (L+V)) ∧
          ∀z∈closedBall (0:ℂ) (L+V),G j z∈D.atlas.leaf y ∧
            P (G j z)=Complex.exp z*Complex.exp ((j:ℂ)*(L:ℂ))*P y ∧
            inner ℝ (G j z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*(Real.exp (L/2))^j*inner ℝ y n) := by
  classical
  intro P
  obtain ⟨L,lp,scale⟩:=there_is_a_fixed_positive_radial_logarithmic_step_whose_actual_exterior_primary_patch_from_every_sufficiently_shallow_nonflat_seed_improves_relative_height_and_retains_any_prescribed_angular_margin D flat normal
  refine ⟨L,lp,?_⟩
  intro V vp
  obtain ⟨B,bp,d,dp,chart⟩:=scale V vp
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr far nf hy
  let h:=fun v:E3=>inner ℝ v n
  let K:Set ℂ:=closedBall 0 (L+V)
  have mark:(L:ℂ)∈K:=by rw [show K=closedBall (0:ℂ) (L+V) from rfl,mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg lp.le];linarith
  let S: Set E3:={q | q∈D.atlas.leaf y ∧ B<‖P q‖ ∧ h q∈Ioo (0:ℝ) (d*‖P q‖)}
  have root:y∈S:=⟨D.atlas.mem_leaf_self _,far,hy⟩
  have nfq(q:E3)(ql:q∈D.atlas.leaf y):¬IsFlatBlowdownPlane D.atlas n (h q):=by
    intro fq
    by_cases e:h y=h q
    · apply nf
      change IsFlatBlowdownPlane D.atlas n (h y)
      rwa [e]
    · rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside fq yr e with up|dn
      · exact (lt_irrefl (h q)) (up q ql)
      · exact (lt_irrefl (h q)) (dn q ql)
  have supply(q:S):∃F:ℂ→E3,F 0=q.val ∧ ContinuousOn F K ∧
      (∀z∈K,F z∈D.atlas.leaf y ∧ P (F z)=Complex.exp z*P q.val ∧ h (F z)∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*h q.val)) ∧
      h (F (L:ℂ)) ≤ Real.exp (L/2)*h q.val := by
    have eq:D.atlas.leaf q.val=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) q.property.1
    obtain ⟨F,center,cont,all,gain⟩:=chart q.val (D.atlas.leaf_subset_regular yr q.property.1) q.property.2.1 (nfq _ q.property.1) q.property.2.2
    exact ⟨F,center,cont,fun z hz=>⟨eq ▸ (all z hz).1,(all z hz).2⟩,gain⟩
  choose F center cont all gain using supply
  have next(q:S):F q (L:ℂ)∈S:=by
    obtain ⟨leaf,proj,pos,_⟩:=all q (L:ℂ) mark
    have rad:‖P (F q (L:ℂ))‖=Real.exp L*‖P q.val‖:=by rw [proj,norm_mul,Complex.norm_exp,Complex.ofReal_re]
    have larger:‖P q.val‖≤‖P (F q (L:ℂ))‖:=by rw [rad];exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr lp.le)
    refine ⟨leaf,q.property.2.1.trans_le larger,pos,(gain q).trans_lt ?_⟩
    rw [rad]
    have e:=mul_lt_mul_of_pos_left q.property.2.2.2 (Real.exp_pos (L/2))
    exact e.trans_le (by
      calc Real.exp (L/2)*(d*‖P q.val‖) ≤ Real.exp L*(d*‖P q.val‖) :=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg dp.le (norm_nonneg _))
           _ = _ :=by ring)
  let q:ℕ→S:=Nat.rec ⟨y,root⟩ (fun _ p=>⟨F p (L:ℂ),next p⟩)
  have project(j:ℕ):P (q j).val=Complex.exp ((j:ℂ)*(L:ℂ))*P y:=by
    induction j with
    | zero=>simp [q]
    | succ j ih=>
      change P (F (q j) (L:ℂ))=_
      rw [(all _ _ mark).2.1,ih,Nat.cast_succ,add_mul,one_mul,Complex.exp_add]
      ring
  have height(j:ℕ):h (q j).val≤(Real.exp (L/2))^j*h y:=by
    induction j with
    | zero=>simp [q]
    | succ j ih=>
      exact (gain (q j)).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by rw [pow_succ];ring))
  refine ⟨fun j=>F (q j),center _,fun j=>center _,?_⟩
  intro j
  refine ⟨cont _,?_⟩
  intro z zk
  obtain ⟨leaf,proj,pos,upper⟩:=all (q j) z zk
  refine ⟨leaf,by rw [proj,project];ring,pos,?_⟩
  exact upper.trans ((mul_le_mul_of_nonneg_left (height j) (by positivity)).trans_eq (by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_fixed_sufficiently_shallow_nonflat_primary_seed_carries_an_infinite_chain_of_genuine_same_leaf_logarithmic_patches_with_exact_radial_centers_and_square_root_height_growth
