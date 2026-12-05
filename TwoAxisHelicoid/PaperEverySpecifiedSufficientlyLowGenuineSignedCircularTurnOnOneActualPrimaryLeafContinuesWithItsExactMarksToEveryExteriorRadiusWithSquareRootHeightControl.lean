import TwoAxisHelicoid.PaperEverySufficientlyShallowNonflatExteriorPrimarySeedStartsOneActualInfiniteRadialLogarithmicStripOfEveryPrescribedFiniteAngularWidthWithSquareRootHeightGrowth
import TwoAxisHelicoid.PaperStrictPhysicalHeightOrderAtOneMarkPropagatesAcrossEveryConnectedParameterSetOfShallowTruePrimaryLiftsWithTheSamePlaneProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem every_given_low_actual_physical_full_turn_on_a_nonflat_primary_leaf_extends_to_all_exterior_radii_with_square_root_height_control_and_preserves_its_whole_marked_initial_arc
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃C>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{R k:ℝ},B<R → |k|=2*Real.pi → ∀γ:C(unitInterval,E3),
      (∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) →
      ¬IsFlatBlowdownPlane D.atlas n (h (γ 0)) → h (γ 0)∈Ioo (0:ℝ) (d*R) →
      ∃G:C(Ici (0:ℝ)×unitInterval,E3),(∀t,G (⟨0,show 0≤(0:ℝ) from le_rfl⟩,t)=γ t) ∧
        ∀u t,G (u,t)∈D.atlas.leaf x ∧ P (G (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
          h (G (u,t))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (γ 0)):=by
  intro P h
  let U:=Ici (0:ℝ)
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨B₁,b₁,d₁,d₁p,match'⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=unitInterval) D flat normal P split
  let V:=2*Real.pi
  have vp:0<V:=mul_pos zero_lt_two Real.pi_pos
  obtain ⟨C,cp,B₂,b₂,d₂,d₂p,draw⟩:=every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth D flat normal vp
  let d:=min d₂ (d₁/C)
  refine ⟨max B₁ B₂,(b₁.trans_le (le_max_left _ _)),d,lt_min d₂p (div_pos d₁p cp),C,cp,?_⟩
  intro x xr nf R k far ak γ arc gn height
  have rp:0<R:=(b₁.trans_le (le_max_left _ _)).trans far
  have p0:P (γ 0)=(R:ℂ):=by simpa using (arc 0).2
  have nr:‖P (γ 0)‖=R:=by rw [p0,Complex.norm_real,Real.norm_of_nonneg rp.le]
  have reg:=D.atlas.leaf_subset_regular xr (arc 0).1
  have eq:D.atlas.leaf (γ 0)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun e=>Set.disjoint_left.mp e (D.atlas.mem_leaf_self _) (arc 0).1
  have low:h (γ 0)<d₂*R:=height.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le)
  have cap:C*h (γ 0)<d₁*R:=by
    have v:=height.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) rp.le)
    change h (γ 0)<d₁/C*R at v
    have r:d₁/C*R=d₁*R/C:=by ring
    rw [r] at v
    simpa only [mul_comm C] using (lt_div_iff₀ cp).mp v
  obtain ⟨F,seed,all⟩:=draw (γ 0) reg (by rw [nr];exact (le_max_right _ _).trans_lt far) gn (by rw [nr];exact ⟨height.1,low⟩)
  let θ(t:unitInterval):Icc (-V) V:=⟨k*t.val,abs_le.mp (by rw [abs_mul,abs_of_nonneg t.property.1,ak];exact mul_le_of_le_one_right vp.le t.property.2)⟩
  have ct:Continuous θ:=Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  let G:C(U×unitInterval,E3):=⟨fun p=>F (p.1,θ p.2),F.continuous.comp (continuous_fst.prodMk (ct.comp continuous_snd))⟩
  have field(u:U)(t:unitInterval):G (u,t)∈D.atlas.leaf x ∧ P (G (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
      h (G (u,t))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (γ 0)):=by
    obtain ⟨m,p,l⟩:=all (u,θ t)
    exact ⟨eq ▸ m,p.trans (congrArg _ p0),l⟩
  let z:U:=⟨0,show 0≤(0:ℝ) from le_rfl⟩
  let f:C(unitInterval,E3):=⟨fun t=>G (z,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have p(t:unitInterval):P (f t)=P (γ t):=by simpa [f,z,(arc t).2] using (field z t).2.1
  have wz(t:unitInterval):R≤‖f t‖:=by
    have r:‖P (f t)‖=R:=by rw [p,(arc t).2,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le];simp
    exact r ▸ (concentrationPlaneProjection_properties flat.1).2.2.1 (f t)
  have start:f 0=γ 0:=by simpa [f,G,z,θ] using seed
  refine ⟨G,match' x xr nf f γ (fun t=>(field z t).1) (fun t=>(arc t).1) (fun t=>?_) p 0 start,field⟩
  have ht:h (f t)≤C*h (γ 0):=by simpa [z,f] using (field z t).2.2.2
  exact ⟨((le_max_left _ _).trans_lt far).trans_le (wz t),by
    rw [abs_of_pos (show 0<h (f t) from (field z t).2.2.1)]
    exact (ht.trans_lt cap).trans_le (mul_le_mul_of_nonneg_left (wz t) d₁p.le)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_given_low_actual_physical_full_turn_on_a_nonflat_primary_leaf_extends_to_all_exterior_radii_with_square_root_height_control_and_preserves_its_whole_marked_initial_arc
