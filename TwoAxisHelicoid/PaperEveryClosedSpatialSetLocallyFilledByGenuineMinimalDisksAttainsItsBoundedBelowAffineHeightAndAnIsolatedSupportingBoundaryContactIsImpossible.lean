import TwoAxisHelicoid.PaperEverySupportingPlaneContactOfAStrictlyOneSidedGenuineBlowdownLeafIsANonisolatedSpatialBoundaryPoint
import TwoAxisHelicoid.PaperClosedMinimalHalfspace
import TwoAxisHelicoid.ConformalDomainStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Complex
open scoped RealInnerProductSpace Topology ContDiff

/-- Each spatial point has a parametrized harmonic conformal immersed disk
whose image is locally in the tested set. -/
def HasLocalPhysicalMinimalPlaques (K:Set E3):Prop:=
  ∀x∈K,∃(X:ℂ→E3)(z:ℂ),X z=x ∧ (∀ᶠ u in 𝓝 z,X u∈K) ∧ HarmonicAt X z ∧
    (inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧ Injective (fderiv ℝ X z)

theorem HasLocalPhysicalMinimalPlaques.translate_rotate {K:Set E3}(pl:HasLocalPhysicalMinimalPlaques K)
    (p:E3)(O:E3≃ₗᵢ[ℝ]E3):HasLocalPhysicalMinimalPlaques ((fun y=>O (y-p)) '' K) := by
  rintro _ ⟨u,um,rfl⟩
  obtain ⟨X,z,at0,inc,harm,iso,inj⟩:=pl u um
  let Z:=fun w=>X w-p
  have hZ:HarmonicAt Z z:=harm.sub (harmonicAt_const p)
  have iZ:inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖:=by simpa only [Z,fderiv_sub_const] using iso
  have jZ:Injective (fderiv ℝ Z z):=by simpa only [Z,fderiv_sub_const] using inj
  exact ⟨O ∘ Z,z,congrArg (fun v=>O (v-p)) at0,inc.mono (fun w mem=>⟨X w,mem,rfl⟩),rotated_physical_harmonic_conformal_immersion O hZ iZ jZ⟩

theorem HasLocalPhysicalMinimalPlaques.a_strict_supporting_plane_contact_cannot_be_an_isolated_boundary_point
    {K:Set E3}(pl:HasLocalPhysicalMinimalPlaques K){n p:E3}(unit:‖n‖=1)
    (above:∀x∈K,inner ℝ n p < inner ℝ n x)(contact:p∈closure K):
    ∀R>0,∃z∈closure K,z≠p ∧ dist z p<R ∧ z∉K := by
  obtain ⟨O,turn⟩:=exists_isometry_with_prescribed_third_coordinate n unit
  let T:=(Homeomorph.subRight p).trans O.toHomeomorph
  let U:=T '' K
  have move(y:E3):T y=O (y-p):=rfl
  have tp:T p=0:=by rw [move,sub_self,map_zero]
  have closureEq:T '' closure K=closure U:=T.image_closure _
  have c0:(0:E3)∈closure U:=closureEq ▸ ⟨p,contact,tp⟩
  have positive:∀y∈U,0<y 2:=by
    rintro _ ⟨x,mem,rfl⟩
    rw [move,turn,inner_sub_left,real_inner_comm n x,real_inner_comm n p]
    exact sub_pos.mpr (above x mem)
  intro R rp
  obtain ⟨y,hy,ne,close,off⟩:=a_strictly_positive_minimal_surface_cannot_have_an_isolated_spatial_boundary_contact_at_the_origin positive c0 (pl.translate_rotate p O) R rp
  rw [←closureEq] at hy
  obtain ⟨z,cz,rfl⟩:=hy
  exact ⟨z,cz,fun eq=>ne (eq ▸ tp),by rwa [move,O.norm_map,←dist_eq_norm] at close,fun hz=>off ⟨z,hz,rfl⟩⟩

theorem HasLocalPhysicalMinimalPlaques.a_nonempty_closed_minimal_set_attains_each_affine_height_bounded_from_below
    {K:Set E3}(pl:HasLocalPhysicalMinimalPlaques K)(closed:IsClosed K)(ne:K.Nonempty)
    {n:E3}(unit:‖n‖=1)(a:ℝ)(low:∀z∈K,a ≤ inner ℝ n z):
    ∃x∈K,∀y∈K,inner ℝ n x ≤ inner ℝ n y := by
  let H:=fun z:E3=>inner ℝ n z
  let h:=sInf (H '' K)
  have bdd:BddBelow (H '' K):=⟨a,by rintro _ ⟨v,vm,rfl⟩;exact low v vm⟩
  have lb(z:E3)(zm:z∈K):h≤H z:=csInf_le bdd ⟨z,zm,rfl⟩
  by_contra missing
  have strict(z:E3)(zm:z∈K):h<H z:=lt_of_le_of_ne (lb z zm) (fun eq=>missing ⟨z,zm,fun y ym=>eq.symm.le.trans (lb y ym)⟩)
  obtain ⟨O,turn⟩:=exists_isometry_with_prescribed_third_coordinate n unit
  let p:=h • n
  let T:=((Homeomorph.subRight p).trans O.toHomeomorph).trans surfaceCartesianEquiv.toHomeomorph
  let V:=T '' K
  have move(x:E3):T x=(surfaceCartesianEquiv (O (x-p))):=rfl
  have Hp:H p=h:=by change inner ℝ n (h • n)=h;rw [real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  have height(x:E3):T x 2=H x-h:=by
    change (O (x-p)) 2=H x-h
    rw [turn,inner_sub_left,real_inner_comm n x,real_inner_comm n p]
    exact congrArg (fun u=>H x-u) Hp
  have pos:∀z∈V,0<z 2:=by rintro _ ⟨x,mem,rfl⟩;rw [height];exact sub_pos.mpr (strict x mem)
  have plaques(x:Fin 3→ℝ)(mem:x∈V):∃(Y:ℂ→Fin 3→ℝ)(z:ℂ),Y z=x ∧ (∀ᶠ w in 𝓝 z,Y w∈V) ∧
      (∀j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z):=by
    obtain ⟨u,um,rfl⟩:=mem
    obtain ⟨X,z,at0,inc,harm,iso,inj⟩:=(pl.translate_rotate p O) _ ⟨u,um,rfl⟩
    have inc':∀ᶠ w in 𝓝 z,(surfaceCartesianEquiv ∘ X) w∈V:=by
      filter_upwards [inc] with w hw
      obtain ⟨v,vm,ve⟩:=hw
      exact ⟨v,vm,congrArg surfaceCartesianEquiv ve⟩
    have der: fderiv ℝ (surfaceCartesianEquiv ∘ X) z=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ X z):=
      (surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z (harm.1.differentiableAt (by simp)).hasFDerivAt).fderiv
    obtain ⟨coords,conf⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
    exact ⟨surfaceCartesianEquiv ∘ X,z,congrArg surfaceCartesianEquiv at0,inc',coords,conf,der ▸ surfaceCartesianEquiv.injective.comp inj⟩
  obtain ⟨B,Bp,away⟩:=closed_positive_minimal_set_has_height_gap (T.isClosedMap _ closed) pos plaques
  have lower:h+B≤h:=le_csInf (ne.image H) (by
    rintro _ ⟨v,vm,rfl⟩
    have bd:=away (T v) ⟨v,vm,rfl⟩
    rw [height] at bd
    linarith)
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasLocalPhysicalMinimalPlaques.a_strict_supporting_plane_contact_cannot_be_an_isolated_boundary_point
#print axioms TwoAxisHelicoid.Paper.HasLocalPhysicalMinimalPlaques.a_nonempty_closed_minimal_set_attains_each_affine_height_bounded_from_below
