import TwoAxisHelicoid.PaperTheTwoInfiniteTurnDirectionsOfEveryBoundedNonflatSingleLeafLocateBothTrueBoundaryPlanesOfItsFullHeightGap
import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- At a fixed projected radius one can reach every higher height in the
same open gap by turning the sheet without moving out along its radius. -/
theorem every_exterior_angular_trace_of_a_bounded_first_merger_leaf_reaches_each_higher_height_before_any_genuine_flat_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){H:ℝ}(hp:0<H):
    ∃R>0,∀y∈D.L\D.P,R<‖P y‖ → (∀z∈D.atlas.leaf y,|inner ℝ z n|≤H) →
    ∀c:ℝ,inner ℝ y n<c → (∀h∈Icc (inner ℝ y n) c,¬IsFlatBlowdownPlane D.atlas n h) →
    ∀G:C({z:ℂ|0≤z.re},E3),G ⟨0,by simp⟩=y → (∀z,G z∈D.atlas.leaf y) → (∀z,P (G z)=Complex.exp z.val*P y) →
    ∃v∈D.atlas.leaf y,inner ℝ v n=c ∧ ‖P v‖=‖P y‖ := by
  classical
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨R,rp,order⟩:=every_bounded_leaf_at_a_nonflat_height_of_an_actual_original_blowdown_has_only_strict_full_turn_order_on_its_exterior_logarithmic_sheets
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc unit orth flat P pn split hp
  obtain ⟨T,_,cluster⟩:=an_infinite_sequence_of_distinct_returns_over_one_far_projected_point_of_an_actual_bounded_leaf_accumulates_on_a_genuine_flat_plane
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc unit orth flat P pn split hp
  refine ⟨max R T,rp.trans_le (le_max_left _ _),?_⟩
  intro y yr far bound c above gap G g0 gr proj
  let h:=fun z:E3=>inner ℝ z n
  have hc:Continuous h:=continuous_id.inner continuous_const
  have gap0:=gap (h y) ⟨le_rfl,above.le⟩
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc unit orth flat yr gap0
  let τ:ℂ:=2*(Real.pi:ℂ)*Complex.I
  have tre:τ.re=0:=by dsimp [τ];rw [Complex.mul_I_re];norm_num
  let Z(k:ℤ):{z:ℂ|0≤z.re}:=⟨(k:ℂ)*τ,by change 0≤((k:ℂ)*τ).re;rw [Complex.mul_re,tre];simp⟩
  have next(k:ℤ):Z (k+1)=exteriorLogarithmicPositiveTurn (Z k):=Subtype.ext (by change ((↑(k+1:ℤ):ℂ)*τ)=(k:ℂ)*τ+τ;push_cast;ring)
  have pZ(k:ℤ):P (G (Z k))=P y:=by
    rw [proj]
    have e:Complex.exp (Z k).val=Complex.exp 0:=Complex.exp_eq_exp_iff_exists_int.mpr ⟨k,by change (k:ℂ)*τ=0+(k:ℂ)*τ;rw [zero_add]⟩
    rw [e,Complex.exp_zero,one_mul]
  have zero:Z 0=⟨0,by simp⟩:=Subtype.ext (by simp [Z])
  obtain ⟨f,base,inc⟩:∃f:ℤ→ℤ,f 0=0 ∧ StrictMono (fun k=>h (G (Z (f k)))):=by
    rcases order y yr ((le_max_left _ _).trans_lt far) gap0 bound G gr proj with up|down
    · refine ⟨id,rfl,strictMono_int_of_lt_succ ?_⟩
      intro k;change inner ℝ (G (Z k)) n< inner ℝ (G (Z (k+1))) n;rw [next];exact up _
    · have anti:StrictAnti (fun k:ℤ=>h (G (Z k))):=strictAnti_int_of_succ_lt (fun k=>by rw [next];exact down _)
      exact ⟨Neg.neg,neg_zero,fun _ _ hk=>anti (neg_lt_neg hk)⟩
  let u:=fun k:ℕ=>G (Z (f (k:ℤ)))
  have ui:Injective u:=by
    intro i j e
    have cast:(i:ℤ)=(j:ℤ):=inc.injective (congrArg h e)
    exact_mod_cast cast
  obtain ⟨v,_,_,_,vf,φ,_,cv⟩:=cluster y yr ((le_max_right _ _).trans_lt far) bound single u (fun k=>gr _) (fun k=>pZ _) ui
  have vy:h y≤h v:=by
    apply ge_of_tendsto (hc.continuousAt.tendsto.comp cv)
    exact Eventually.of_forall (fun k=>by
      have e:=inc.monotone (show (0:ℤ)≤(φ k:ℤ) by exact_mod_cast Nat.zero_le _)
      simpa only [base,zero,g0,u,Function.comp_apply] using e)
  have vc:c<h v:=lt_of_not_ge (fun le=>gap (h v) ⟨vy,le⟩ vf)
  obtain ⟨j,jh⟩:=((hc.continuousAt.tendsto.comp cv).eventually (lt_mem_nhds vc)).exists
  let J:ℝ→{z:ℂ|0≤z.re}:=fun t=>⟨(t:ℂ)*Complex.I,by simp⟩
  have jc:Continuous J:=Continuous.subtype_mk (by fun_prop) _
  let k:=f (φ j:ℤ)
  have eq:J (Z k).val.im=Z k:=Subtype.ext (by apply Complex.ext <;> simp [J,Z,τ,Complex.mul_re,Complex.mul_im])
  have j0:J 0=Z 0:=by simp [J,Z]
  have lower:h (G (J 0))≤c:=by rw [j0,zero,g0];exact above.le
  have upper:c≤h (G (J (Z k).val.im)):=by rw [eq];exact jh.le
  obtain ⟨θ,val⟩:=intermediate_value_univ (f:=fun t=>h (G (J t))) 0 (Z k).val.im (hc.comp (G.continuous.comp jc)) ⟨lower,upper⟩
  refine ⟨G (J θ),gr _,val,?_⟩
  rw [proj,norm_mul,show ‖Complex.exp (J θ).val‖=1 from Complex.norm_exp_ofReal_mul_I θ,one_mul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_exterior_angular_trace_of_a_bounded_first_merger_leaf_reaches_each_higher_height_before_any_genuine_flat_plane
