import TwoAxisHelicoid.PaperAllCenteredOriginalLogarithmicHalfStripsAgreeOnTheirEntireCommonPhysicalDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- The sign of an increasing half turn is the same on both sides of
the true geometrical straight ray and at every angle and radius in
each two-sided window. -/
theorem the_actual_centered_material_logarithmic_window_has_one_strict_axial_height_order
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m u:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))(hu:inner ℝ m u=0)(f:s.carrier≃ₜs.carrier)
    (ax:∀q,P (coordinateToEuclidean (s.position (f q)))= -P (coordinateToEuclidean (s.position q)) ∧
      inner ℝ m (coordinateToEuclidean (s.position (f q)))=inner ℝ m (coordinateToEuclidean (s.position q)))
    {A:ℝ}(wa:Real.pi≤A)(w:TrueCenteredAxialLogarithmicWindow s N m u P A):
    let D:Set ℂ:={z:ℂ|w.threshold≤z.re ∧ |z.im|≤A}
    let H:=fun z:D=>inner ℝ m (coordinateToEuclidean (s.position (w.graph z)))
    (∀z v:D,(v:ℂ)=(z:ℂ)+(Real.pi:ℂ)*Complex.I→H z<H v) ∨
    (∀z v:D,(v:ℂ)=(z:ℂ)+(Real.pi:ℂ)*Complex.I→H v<H z):=by
  intro D H
  have ap:=Real.pi_pos.trans_le wa
  let T:=Ici w.threshold × Icc (-A) (A-Real.pi)
  let loc0:T→ℂ:=fun x=>(x.1:ℝ)+((x.2:ℝ):ℂ)*Complex.I
  let loc1:T→ℂ:=fun x=>loc0 x+(Real.pi:ℂ)*Complex.I
  have parts0(x:T):(loc0 x).re=(x.1:ℝ) ∧ (loc0 x).im=(x.2:ℝ):=by simp [loc0]
  have parts1(x:T):(loc1 x).re=(x.1:ℝ) ∧ (loc1 x).im=(x.2:ℝ)+Real.pi:=by simp [loc1,(parts0 x).1,(parts0 x).2]
  let j:T→D:=fun x=>⟨loc0 x,by rw [(parts0 x).1];exact x.1.2,by rw [(parts0 x).2];exact abs_le.mpr ⟨x.2.2.1,x.2.2.2.trans (sub_le_self _ Real.pi_pos.le)⟩⟩
  let k:T→D:=fun x=>⟨loc1 x,by rw [(parts1 x).1];exact x.1.2,by rw [(parts1 x).2];apply abs_le.mpr;exact ⟨by linarith [x.2.2.1,Real.pi_pos],by linarith [x.2.2.2]⟩⟩
  have rC:Continuous (fun x:T=>(x.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have aC:Continuous (fun x:T=>(x.2:ℝ)):=continuous_subtype_val.comp continuous_snd
  have lc:Continuous loc0:=(Complex.continuous_ofReal.comp rC).add ((Complex.continuous_ofReal.comp aC).mul continuous_const)
  have jc:Continuous j:=lc.subtype_mk _
  have kc:Continuous k:=(lc.add continuous_const).subtype_mk _
  let a:C(T,s.carrier):=⟨w.graph ∘ k,w.graph.continuous.comp kc⟩
  let b:C(T,s.carrier):=⟨f ∘ w.graph ∘ j,f.continuous.comp (w.graph.continuous.comp jc)⟩
  let X:=coordinateToEuclidean ∘ s.position
  have eq(x:T):P (X (a x))=P (X (b x)):=by
    change P (coordinateToEuclidean (s.position (w.graph (k x))))=P (coordinateToEuclidean (s.position (f (w.graph (j x)))))
    rw [(ax _).1,w.projection,w.projection]
    change Complex.exp (loc0 x+(Real.pi:ℂ)*Complex.I)= -Complex.exp (loc0 x)
    rw [Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  have pr(x:T):fixedNormalProjection m (X (a x))=fixedNormalProjection m (X (b x)):=by apply sub_eq_zero.mp;rw [←map_sub,←norm_eq_zero,iso,map_sub,eq,sub_self,norm_zero]
  let _:PreconnectedSpace (Ici w.threshold):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let _:PreconnectedSpace (Icc (-A) (A-Real.pi)):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let o:T:=(⟨w.threshold,le_refl w.threshold⟩,⟨0,neg_nonpos.mpr ap.le,sub_nonneg.mpr wa⟩)
  have oz:(j o:ℂ).im=0:=(parts0 o).2
  have op:(k o:ℂ).im=Real.pi:=((parts1 o).2).trans (zero_add Real.pi)
  have at0:H (j o)=0:=by change inner ℝ m (coordinateToEuclidean (s.position (w.graph (j o))))=0;rw [w.seed (j o) oz,real_inner_smul_right,hu,mul_zero]
  have atπ:H (k o)≠0:=w.halfTurn _ (op.trans_ne Real.pi_pos.ne') (by rw [op,Complex.exp_pi_mul_I];simp)
  let V:=fun x:T=>H (k x)-H (j x)
  have hC:Continuous H:=(innerSL ℝ m).continuous.comp (coordinateToEuclidean.continuous.comp (s.closedEmbedding.continuous.comp w.graph.continuous))
  have c:Continuous V:=(hC.comp kc).sub (hC.comp jc)
  have ne(x:T):V x≠0:=by
    intro bad
    have ab:a x=b x:=the_two_transverse_coordinates_and_true_height_separate_original_material_points s mu P ker (eq _) ((sub_eq_zero.mp bad).trans (ax _).2.symm)
    have co:=a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu a b (fun j=>w.transverse (k j)) pr x ab o
    exact atπ (((congrArg (fun q=>inner ℝ m (X q)) co).trans (ax _).2).trans at0)
  have sign:=(isPreconnected_range c).subset_or_subset (isOpen_Iio (a:=(0:ℝ))) isOpen_Ioi
    (disjoint_left.mpr (fun x (a:x<0) (b:0<x)=>a.not_ge b.le)) (show range V⊆Iio 0∪Ioi 0 by rintro _ ⟨x,rfl⟩;exact lt_or_gt_of_ne (ne x))
  have cover(z v:D)(shift:(v:ℂ)=(z:ℂ)+(Real.pi:ℂ)*Complex.I):∃x:T,j x=z ∧ k x=v:=by
    have vi:(v:ℂ).im=(z:ℂ).im+Real.pi:=by rw [shift];simp
    let x:T:=(⟨(z:ℂ).re,z.2.1⟩,⟨(z:ℂ).im,(abs_le.mp z.2.2).1,by linarith only [vi,(abs_le.mp v.2.2).2]⟩)
    have ex:loc0 x=(z:ℂ):=Complex.ext (parts0 x).1 (parts0 x).2
    exact ⟨x,Subtype.ext ex,Subtype.ext (by change loc0 x+(Real.pi:ℂ)*Complex.I=_;rw [ex,←shift])⟩
  rcases sign with neg|pos
  · right
    intro z v shift
    obtain ⟨x,rfl,rfl⟩:=cover _ _ shift
    exact sub_neg.mp (neg (mem_range_self x))
  · left
    intro z v shift
    obtain ⟨x,rfl,rfl⟩:=cover _ _ shift
    exact sub_pos.mp (pos (mem_range_self x))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_centered_material_logarithmic_window_has_one_strict_axial_height_order

