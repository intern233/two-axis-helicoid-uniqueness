import TwoAxisHelicoid.PaperOnEachCompactMaterialRectangleAnActualComplexHeightWithOppositeRealPartSignsOnTheAngularSidesAndOppositeNormBoundsOnTheTwoRimsHasATrueImaginaryFiberMarkAtTheGivenNorm
import TwoAxisHelicoid.PaperTrueMaterialRectanglesOnAllConcentricFixedFrameWindowsWithTheSameInnerRowGlueUniquelyToAProperEmbeddedInfiniteOutwardSpiralWheneverTheTrueProjectionIsRegular
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology unitInterval

theorem eventual_conditions_on_a_properly_mapped_infinite_material_rectangle_hold_at_every_angle_above_one_finite_radius
    {M:Type*}[TopologicalSpace M]{B:ℝ}{F:Ici (1:ℝ) × Icc (0:ℝ) B→M}
    (proper:IsProperMap F){P:M→Prop}(ev:∀ᶠ p in cocompact M,P p):
    ∃R ≥ 1,∀(r:Ici (1:ℝ)),R≤r.val→∀t:Icc (0:ℝ) B,P (F (r,t)):=by
  obtain ⟨K,ck,out⟩:=mem_cocompact.mp ev
  let V:=F ⁻¹' K
  have compact:IsCompact V:=proper.isCompact_preimage ck
  obtain ⟨b,bound⟩:=compact.bddAbove_image (f:=fun z:Ici (1:ℝ) × Icc (0:ℝ) B=>z.1.val) (continuous_subtype_val.comp continuous_fst).continuousOn
  refine ⟨max 1 (b+1),le_max_left _ _,?_⟩
  intro r hr t
  apply out
  intro hit
  have h:=bound (show r.val∈(fun z:Ici (1:ℝ) × Icc (0:ℝ) B=>z.1.val) '' V from ⟨(r,t),hit,rfl⟩)
  linarith [le_max_right (1:ℝ) (b+1)]

/-- Every disjoint half-turn produces a separate mark at the same absolute
imaginary height. The sign of that imaginary height may vary by wedge. -/
theorem each_disjoint_half_turn_of_one_proper_infinite_spiral_contributes_a_distinct_actual_mark_at_one_common_zero_real_height_and_absolute_imaginary_height
    {M:Type*}[TopologicalSpace M]{B t:ℝ}{j:ℕ}(tp:0≤t)(room:t+j≤B)
    (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,M))(emb:Injective F)(proper:IsProperMap F){G:M→ℂ}
    (esc:Tendsto (fun p=>‖G p‖) (cocompact M) atTop){U:Set M}(big:U∈cocompact M)
    (cont:∀p∈U,ContinuousAt G p)(L:M→ℝ)(realpart:∀ᶠ p in cocompact M,(G p).re=L p)
    (signs:∀(i:Fin j)(r:Ici (1:ℝ))(v w:Icc (0:ℝ) B),v.val=t+i.val → w.val=t+i.val+1/2 →
      L (F (r,v))≤0 ∧ 0≤L (F (r,w))):
    ∃(b:ℝ)(pins:Fin j→M),Injective pins ∧ (∀i,pins i∈U) ∧ ∀i,(G (pins i)).re=0 ∧ ‖G (pins i)‖=b:=by
  obtain ⟨R,rp,far⟩:=eventual_conditions_on_a_properly_mapped_infinite_material_rectangle_hold_at_every_angle_above_one_finite_radius proper
    (show ∀ᶠ p in cocompact M,p∈U ∧ (G p).re=L p from inter_mem big realpart)
  let r₀:Ici (1:ℝ):=⟨R,rp⟩
  let row:=fun w:Icc (0:ℝ) B=>G (F (r₀,w))
  have cr:Continuous row:=by
    have c:Continuous (fun w:Icc (0:ℝ) B=>F (r₀,w)):=F.continuous.comp ((continuous_const (y:=r₀)).prodMk continuous_id)
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (cont _ (far r₀ le_rfl w).1).comp (f:=fun y=>F (r₀,y)) c.continuousAt
  obtain ⟨b,bd⟩:=isCompact_univ.bddAbove_image cr.norm.continuousOn
  obtain ⟨R',_,high⟩:=eventual_conditions_on_a_properly_mapped_infinite_material_rectangle_hold_at_every_angle_above_one_finite_radius proper (esc (eventually_ge_atTop b))
  let stop:=max R R'
  have rs:R ≤ stop:=le_max_left _ _
  let radial(x:unitInterval):Ici (1:ℝ):=⟨R+x.val*(stop-R),by change 1 ≤ R+x.val*(stop-R);exact rp.trans (le_add_of_nonneg_right (mul_nonneg x.property.1 (sub_nonneg.mpr rs)))⟩
  have above(x:unitInterval):R ≤ (radial x).val:=by dsimp [radial];nlinarith only [mul_nonneg x.property.1 (sub_nonneg.mpr rs)]
  have rc:Continuous radial:=(continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
  let angular(i:Fin j)(x:unitInterval):Icc (0:ℝ) B:=⟨t+i.val+x.val/2,by
    have ij:(i.val:ℝ)+1≤j:=by exact_mod_cast i.isLt
    constructor <;> linarith [x.property.1,x.property.2,show 0≤(i.val:ℝ) by positivity]⟩
  have ac(i:Fin j):Continuous (angular i):=(continuous_const.add (continuous_subtype_val.div_const _)).subtype_mk _
  let point(i:Fin j)(q:unitInterval × unitInterval):=F (radial q.2,angular i q.1)
  have pc(i:Fin j):Continuous (point i):=F.continuous.comp ((rc.comp continuous_snd).prodMk ((ac i).comp continuous_fst))
  have complexChart(i:Fin j):Continuous (G ∘ point i):=continuous_iff_continuousAt.mpr fun q=>(cont _ (far _ (above q.2) _).1).comp (f:=point i) (pc i).continuousAt
  have zeros(i:Fin j):∃q:unitInterval×unitInterval,(G (point i q)).re=0 ∧ ‖G (point i q)‖=b:=by
    let Cg:C(unitInterval×unitInterval,ℂ):=⟨G∘point i,complexChart i⟩
    have sg(r:Ici (1:ℝ)):=signs i r (angular i 0) (angular i 1) (by simp [angular]) (by simp [angular])
    apply an_actual_continuous_complex_height_with_opposite_angular_real_signs_and_opposite_radial_norm_bounds_on_a_rectangle_attains_a_pure_imaginary_value_of_the_prescribed_norm Cg
    · intro v
      change (G (F (radial v,angular i 0))).re≤0
      rw [(far _ (above v) _).2];exact (sg _).1
    · intro v
      change 0≤(G (F (radial v,angular i 1))).re
      rw [(far _ (above v) _).2];exact (sg _).2
    · intro x
      have same:radial 0=r₀:=Subtype.ext (by simp [radial,r₀])
      change ‖G (F (radial 0,angular i x))‖≤b
      rw [same];exact bd ⟨angular i x,mem_univ _,rfl⟩
    · intro x
      have endR:(radial 1).val=stop:=by simp [radial]
      apply high (radial 1) (endR ▸ le_max_right _ _)
  choose q qeq using zeros
  refine ⟨b,fun i=>point i (q i),?_,fun i=>(far _ (above _) _).1,qeq⟩
  intro i k same
  have pos:=congrArg (fun z:Ici (1:ℝ) × Icc (0:ℝ) B=>z.2.val) (emb same)
  change t+i.val+(q i).1.val/2=t+k.val+(q k).1.val/2 at pos
  apply Fin.ext
  rcases lt_trichotomy i.val k.val with less|same|more
  · have h:(i.val:ℝ)+1≤k.val:=by exact_mod_cast less
    linarith [(q i).1.property.2,(q k).1.property.1]
  · exact same
  · have h:(k.val:ℝ)+1 ≤ i.val:=by exact_mod_cast more
    linarith [(q k).1.property.2,(q i).1.property.1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eventual_conditions_on_a_properly_mapped_infinite_material_rectangle_hold_at_every_angle_above_one_finite_radius
#print axioms TwoAxisHelicoid.Paper.each_disjoint_half_turn_of_one_proper_infinite_spiral_contributes_a_distinct_actual_mark_at_one_common_zero_real_height_and_absolute_imaginary_height
