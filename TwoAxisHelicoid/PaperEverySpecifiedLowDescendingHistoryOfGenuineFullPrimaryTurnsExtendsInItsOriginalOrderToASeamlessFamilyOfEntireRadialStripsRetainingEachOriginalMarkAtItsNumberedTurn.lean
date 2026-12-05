import TwoAxisHelicoid.PaperEverySpecifiedSufficientlyLowGenuineSignedCircularTurnOnOneActualPrimaryLeafContinuesWithItsExactMarksToEveryExteriorRadiusWithSquareRootHeightControl
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem any_prescribed_sufficiently_low_descending_sequence_of_genuine_full_angular_turns_extends_as_a_coherent_strictly_ordered_family_of_marked_exterior_strips
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃C>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{R k:ℝ},B<R → |k|=2*Real.pi → ∀γ:ℕ→C(unitInterval,E3),
     (∀i t,γ i t∈D.atlas.leaf x ∧ P (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) →
     (∀i,γ i 1=γ (i+1) 0 ∧ h (γ (i+1) 0)<h (γ i 0)) →
     (∀i,¬IsFlatBlowdownPlane D.atlas n (h (γ i 0)) ∧ h (γ i 0)∈Ioo (0:ℝ) (d*R)) →
     ∃G:ℕ→C(Ici (0:ℝ)×unitInterval,E3),(∀i t,G i (⟨0,show 0≤(0:ℝ) from le_rfl⟩,t)=γ i t) ∧
      (∀i u,G i (u,1)=G (i+1) (u,0)) ∧ ∀i u t,G i (u,t)∈D.atlas.leaf x ∧
       P (G i (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
       h (G i (u,t))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (γ i 0)) ∧ h (G (i+1) (u,t))<h (G i (u,t)):=by
  intro P h
  let _ :PreconnectedSpace (Ici (0:ℝ)):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨B₀,b₀,d₀,d₀p,C,cp,draw⟩:=every_given_low_actual_physical_full_turn_on_a_nonflat_primary_leaf_extends_to_all_exterior_radii_with_square_root_height_control_and_preserves_its_whole_marked_initial_arc D flat normal
  obtain ⟨B₁,b₁,d₁,d₁p,match'⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=Ici (0:ℝ)) D flat normal P split
  obtain ⟨B₂,b₂,d₂,d₂p,order⟩:=on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone (T:=Ici (0:ℝ)×unitInterval) D flat normal
  let D₀:=min d₁ d₂
  have pos:0<D₀:=lt_min d₁p d₂p
  let d:=min d₀ (D₀/C)
  refine ⟨max B₀ (max B₁ B₂),b₀.trans_le (le_max_left _ _),d,lt_min d₀p (div_pos pos cp),C,cp,?_⟩
  intro x xr nf R k far ak γ arc seq low
  have b0:B₀<R:=(le_max_left _ _).trans_lt far
  have b1:B₁<R:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt far
  have b2:B₂<R:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt far
  have rp:=b₀.trans b0
  have input(i:ℕ):h (γ i 0)∈Ioo (0:ℝ) (d₀*R):=⟨(low i).2.1,(low i).2.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le)⟩
  choose G start spec using fun i=>draw x xr nf b0 ak (γ i) (arc i) (low i).1 (input i)
  have wide(i:ℕ)(u:Ici (0:ℝ))(t:unitInterval):Real.exp u.val*R≤‖G i (u,t)‖:=by
    have nr:‖P (G i (u,t))‖=Real.exp u.val*R:=by rw [(spec i u t).2.1,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le];simp
    exact nr ▸ (concentrationPlaneProjection_properties flat.1).2.2.1 _
  have range'(i:ℕ)(u:Ici (0:ℝ))(t:unitInterval):R≤‖G i (u,t)‖:=(le_mul_of_one_le_left rp.le (Real.one_le_exp u.property)).trans (wide i u t)
  have cap(i:ℕ):C*h (γ i 0)<D₀*R:=by
    have z:=(low i).2.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) rp.le)
    change h (γ i 0)<D₀/C*R at z
    rw [show D₀/C*R=D₀*R/C by ring] at z
    simpa only [mul_comm C] using (lt_div_iff₀ cp).mp z
  have shallow(i:ℕ)(u:Ici (0:ℝ))(t:unitInterval):|h (G i (u,t))|<D₀*‖G i (u,t)‖:=by
    rw [abs_of_pos (spec i u t).2.2.1]
    calc
      _≤C*Real.exp (u.val/2)*h (γ i 0):=(spec i u t).2.2.2
      _=(C*h (γ i 0))*Real.exp (u.val/2):=by ring
      _<(D₀*R)*Real.exp (u.val/2):=mul_lt_mul_of_pos_right (cap i) (Real.exp_pos _)
      _≤(D₀*R)*Real.exp u.val:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (half_le_self u.property)) (mul_nonneg pos.le rp.le)
      _=D₀*(Real.exp u.val*R):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (wide i u t) pos.le
  let z:Ici (0:ℝ):=⟨0,show 0≤(0:ℝ) from le_rfl⟩
  refine ⟨G,start,?_,?_⟩
  · intro i
    let row(j:ℕ)(t:unitInterval):C(Ici (0:ℝ),E3):=⟨fun u=>G j (u,t),(G j).continuous.comp (continuous_id.prodMk continuous_const)⟩
    have pr(u:Ici (0:ℝ)):P (row i 1 u)=P (row (i+1) 0 u):=by
      have eq(t:unitInterval)(j:ℕ):P (row j t u)=Complex.exp (u.val:ℂ)*P (γ j t):=by rw [show P (row j t u)=_ from (spec j u t).2.1,(arc j t).2,Complex.exp_add,mul_assoc]
      rw [eq,eq,(seq i).1]
    exact match' x xr nf (row i 1) (row (i+1) 0) (fun u=>(spec _ u _).1) (fun u=>(spec _ u _).1) (fun u=>⟨b1.trans_le (range' _ u _),(shallow _ u _).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩) pr z (((start _ _).trans (seq i).1).trans (start _ _).symm)
  · intro i u t
    refine ⟨(spec i u t).1,(spec i u t).2.1,(spec i u t).2.2,?_⟩
    apply order x xr nf (G (i+1)) (G i) _ (z,0) (u,t) _
    · intro p
      exact ⟨(spec _ _ _).1,(spec _ _ _).1,(spec _ _ _).2.1.trans (spec _ _ _).2.1.symm,b2.trans_le (range' _ _ _),(shallow _ _ _).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))⟩
    · change h (G (i+1) (z,0))<h (G i (z,0))
      rw [show G (i+1) (z,0)=_ from start _ _,show G i (z,0)=_ from start _ _]
      exact (seq i).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_prescribed_sufficiently_low_descending_sequence_of_genuine_full_angular_turns_extends_as_a_coherent_strictly_ordered_family_of_marked_exterior_strips
