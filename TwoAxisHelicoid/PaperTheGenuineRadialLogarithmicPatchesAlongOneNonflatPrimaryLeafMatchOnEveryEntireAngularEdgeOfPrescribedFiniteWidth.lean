import TwoAxisHelicoid.PaperOneFixedShallowExteriorPointOfANonflatPrimaryLeafStartsAnInfiniteChainOfGenuineLogarithmicDisksWithCoincidentRadialCentersAndSublinearPhysicalHeight
import TwoAxisHelicoid.PaperTwoContinuousSpatialLiftsOnTheSameActualNonflatPrimaryLeafAgreeOnAnyConnectedDomainIfOneStaysInTheShallowExteriorConeAndTheyMeetOnce
set_option maxHeartbeats 1500000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L:ℝ,0<L ∧ ∀V:ℝ,0<V → ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℕ→ℂ→E3,G 0 0=y ∧ (∀j,∀v∈Icc (-V) V,G j ((L:ℂ)+(v:ℂ)*I)=G (j+1) ((v:ℂ)*I)) ∧
        ∀j,ContinuousOn (G j) (closedBall 0 (L+V)) ∧
          ∀z∈closedBall (0:ℂ) (L+V),G j z∈D.atlas.leaf y ∧
            P (G j z)=Complex.exp z*Complex.exp ((j:ℂ)*(L:ℂ))*P y ∧
            inner ℝ (G j z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*(Real.exp (L/2))^j*inner ℝ y n) := by
  intro P
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨L,lp,build⟩:=every_fixed_sufficiently_shallow_nonflat_primary_seed_carries_an_infinite_chain_of_genuine_same_leaf_logarithmic_patches_with_exact_radial_centers_and_square_root_height_growth D flat normal
  refine ⟨L,lp,?_⟩
  intro V vp
  let J:=Icc (-V) V
  let zero:J:=⟨0,(neg_nonpos.mpr vp.le),vp.le⟩
  let _ :Nonempty J:=⟨zero⟩
  let _ :PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨S,_,κ,κp,agree⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=J) D flat normal P split
  obtain ⟨R,rp,d,dp,draw⟩:=build V vp
  let H:=minimalGraphSeparationHarnackConstant^2*Real.exp (V/4)
  have hp:0<H:=mul_pos (sq_pos_of_pos (zero_lt_one.trans_le sector_harnack_constant_one_le)) (Real.exp_pos _)
  refine ⟨max R S,rp.trans_le (le_max_left _ _),min d (κ/H),lt_min dp (div_pos κp hp),?_⟩
  intro y yr far nf hy
  obtain ⟨G,gy,centers,fields⟩:=draw y yr ((le_max_left _ _).trans_lt far) nf ⟨hy.1,hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
  have small:H*inner ℝ y n<κ*‖P y‖:=by
    have initial:=hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg (P y)))
    rw [show (κ/H)*‖P y‖=(κ*‖P y‖)/H by ring] at initial
    simpa only [mul_comm H] using (lt_div_iff₀ hp).mp initial
  refine ⟨G,gy,?_,fields⟩
  intro j v hv
  let b:J→ℂ:=fun i=>(i.val:ℂ)*I
  let c:J→ℂ:=fun i=>(L:ℂ)+b i
  let K:=closedBall (0:ℂ) (L+V)
  have nb(i:J):‖b i‖≤V:=by
    change ‖(i.val:ℂ)*I‖≤V
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr i.property
  have bk(i:J):b i∈K:=by apply mem_closedBall.mpr;rw [dist_zero_right];exact (nb i).trans (le_add_of_nonneg_left lp.le)
  have ck(i:J):c i∈K:=by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real,Real.norm_of_nonneg lp.le]) (nb i))
  have cb:Continuous b:=(Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
  have cc:Continuous c:=continuous_const.add cb
  let f:C(J,E3):=⟨fun i=>G (j+1) (b i),((fields (j+1)).1.comp_continuous cb bk)⟩
  let g:C(J,E3):=⟨fun i=>G j (c i),((fields j).1.comp_continuous cc ck)⟩
  have leaf₁(i:J):f i∈D.atlas.leaf y:=((fields _).2 _ (bk i)).1
  have leaf₂(i:J):g i∈D.atlas.leaf y:=((fields _).2 _ (ck i)).1
  have p₁(i:J):P (f i)=Complex.exp (b i)*Complex.exp (((j+1:ℕ):ℂ)*(L:ℂ))*P y:=((fields _).2 _ (bk i)).2.1
  have equal(i:J):P (f i)=P (g i):=by
    rw [p₁,show P (g i)=_ from ((fields j).2 _ (ck i)).2.1]
    simp only [c,Complex.exp_add,Nat.cast_succ,add_mul,one_mul]
    ring
  have normp(i:J):‖P (f i)‖=(Real.exp L)^(j+1)*‖P y‖:=by
    rw [p₁,norm_mul,norm_mul,Complex.norm_exp]
    have im:(b i).re=0:=by simp [b,Complex.mul_re]
    rw [im,Real.exp_zero,one_mul,Complex.exp_nat_mul,norm_pow,Complex.norm_exp,Complex.ofReal_re]
  have cone(i:J):S<‖f i‖ ∧ |inner ℝ (f i) n|<κ*‖f i‖:=by
    have normlb:‖P y‖≤‖P (f i)‖:=by rw [normp];exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (Real.one_le_exp_iff.mpr lp.le))
    obtain ⟨pos,up⟩:=((fields _).2 _ (bk i)).2.2
    have cmp:minimalGraphSeparationHarnackConstant^2*Real.exp (‖b i‖/4) ≤ H:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (nb i) (by norm_num))) (sq_nonneg _)
    have powers:(Real.exp (L/2))^(j+1)≤(Real.exp L)^(j+1):=pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (half_le_self lp.le)) _
    have pp:=pow_pos (Real.exp_pos L) (j+1)
    refine ⟨((le_max_right _ _).trans_lt far).trans_le (normlb.trans (pn _)),?_⟩
    rw [abs_of_pos (show 0< inner ℝ (f i) n from pos)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pn (f i)) κp.le)
    rw [normp]
    calc inner ℝ (f i) n ≤ _ := up
         _ ≤ H*(Real.exp L)^(j+1)*inner ℝ y n :=mul_le_mul_of_nonneg_right (mul_le_mul cmp powers (by positivity) hp.le) hy.1.le
         _ = (H*inner ℝ y n)*(Real.exp L)^(j+1) :=by ring
         _ < (κ*‖P y‖)*(Real.exp L)^(j+1) :=mul_lt_mul_of_pos_right small pp
         _ = _ :=by ring
  have start:f zero=g zero:=by
    simpa [f,g,b,c,zero] using centers j
  exact (agree y yr nf f g leaf₁ leaf₂ cone equal zero start ⟨v,hv⟩).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges
