import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
theorem actual_heights_in_an_arbitrary_vertical_fiber_of_an_embedded_material_surface_are_in_bijection_with_its_true_material_points_in_any_specified_height_set
    {M:Type*}(Y:M→E3)(inj:Injective Y){m:E3}(mu:‖m‖=1)(z:ℂ)(S:Set ℝ):
    let P:=concentrationPlaneProjection mu
    let J:=concentrationPlaneInclusion mu
    let H:=fun p:M=>inner ℝ (Y p) m
    ∃e:({p:M|P (Y p)=z ∧ H p∈S}:Set M) ≃ ({h:ℝ|h∈S ∧ J z+h • m∈range Y}:Set ℝ),∀p,(e p).val=H p.val:=by
  intro P J H
  let Mz:={p:M|P (Y p)=z ∧ H p∈S}
  let Hz:={h:ℝ|h∈S ∧ J z+h • m∈range Y}
  have dec(p:M):J (P (Y p))+H p • m=Y p:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 _
  let f:Mz→Hz:=fun p=>⟨H p.val,p.property.2,p.val,(p.property.1 ▸ dec p.val).symm⟩
  have bj:Bijective f:=by
    constructor
    · intro p q eq
      apply Subtype.ext
      apply inj
      exact (dec _).symm.trans ((congrArg₂ (fun t h=>J t+h • m) (p.property.1.trans q.property.1.symm) (congrArg Subtype.val eq)).trans (dec _))
    · rintro ⟨b,hb,p,yp⟩
      have foot:P (Y p)=z:=by rw [yp,map_add,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,add_zero,(concentrationPlaneProjection_properties mu).1]
      have ht:H p=b:=by
        change inner ℝ (Y p) m=b
        have ort:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates mu) z).property
        rw [yp,inner_add_left,show inner ℝ (J z) m=0 from ort,real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,zero_add]
      exact ⟨⟨p,foot,ht ▸ hb⟩,Subtype.ext ht⟩
  exact ⟨Equiv.ofBijective _ bj,fun _=>rfl⟩
theorem a_global_strictly_height_ordered_finite_array_exhausting_each_true_material_fiber_preserves_its_exact_count_at_every_parameter
    {K M:Type*}(H:M→ℝ)(E:K→Set M){n:ℕ}(G:Fin n→K→M)
    (sorted:∀q,StrictMono (fun i=>H (G i q)))(full:∀q,range (fun i=>G i q)=E q)(q:K):
    (E q).Finite ∧ Nat.card (E q)=n:=by
  let f:Fin n→E q:=fun i=>⟨G i q,full q ▸ mem_range_self i⟩
  have bj:Bijective f:=by
    constructor
    · intro i j eq
      exact (sorted q).injective (congrArg H (congrArg Subtype.val eq))
    · intro p
      obtain ⟨i,hi⟩:=(show p.val∈range (fun i=>G i q) from (full q).symm ▸ p.property)
      exact ⟨i,Subtype.ext hi⟩
  let e:=Equiv.ofBijective f bj
  exact ⟨Finite.of_equiv (Fin n) e,(Nat.card_congr e.symm).trans (Nat.card_fin n)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_heights_in_an_arbitrary_vertical_fiber_of_an_embedded_material_surface_are_in_bijection_with_its_true_material_points_in_any_specified_height_set
#print axioms TwoAxisHelicoid.Paper.a_global_strictly_height_ordered_finite_array_exhausting_each_true_material_fiber_preserves_its_exact_count_at_every_parameter
