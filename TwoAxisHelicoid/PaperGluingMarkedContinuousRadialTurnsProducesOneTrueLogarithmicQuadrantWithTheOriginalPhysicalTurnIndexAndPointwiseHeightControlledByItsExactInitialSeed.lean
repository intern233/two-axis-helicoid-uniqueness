import TwoAxisHelicoid.PaperOrdinaryLogQuadrantCoordinates
import TwoAxisHelicoid.PaperGlueRadialTimeStrips
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem matched_strictly_ordered_radial_turns_glue_to_a_single_logarithmic_quadrant_retaining_the_original_index_of_every_full_turn_and_every_seed_dependent_height_bound {Λ:Set E3}(P:E3→L[ℝ]ℂ)(h:E3→ℝ){R C k:ℝ}(kn:k≠0)(period:Complex.exp ((k:ℂ)*I)=1)
    (m:ℕ→ℝ)(G:ℕ→C(Ici (0:ℝ)×unitInterval,E3))
    (edge:∀i u,G i (u,1)=G (i+1) (u,0))
    (all:∀i u t,G i (u,t)∈Λ ∧ P (G i (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
       h (G i (u,t))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*m i) ∧ h (G (i+1) (u,t))<h (G i (u,t))):
    ∃Y:C(ℂ,E3),(∀z,Y z∈Λ) ∧
      (∀(i:ℕ)(u:Ici (0:ℝ))(t:unitInterval),Y ⟨u.val,k*((i:ℝ)+t.val)⟩=G i (u,t)) ∧
      ∀z:ℂ,0≤z.re→0≤z.im/k→P (Y z)=Complex.exp z*(R:ℂ) ∧
        0<h (Y (z+k • I)) ∧ h (Y (z+k • I))<h (Y z) ∧ h (Y z)≤C*Real.exp (z.re/2)*m ⌊z.im/k⌋₊:=by
  let U:=Ici (0:ℝ)
  let rows(i:ℕ):C(unitInterval×U,E3):=⟨fun p=>G i (p.2,p.1),(G i).continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  obtain ⟨F,records⟩:=glue_continuous_halfline_strips rows edge
  let c:=closedLogQuadrantCoordinates k
  let swap:C(U×U,U×U):=⟨fun p=>(p.2,p.1),continuous_snd.prodMk continuous_fst⟩
  let Y:=F.comp (swap.comp ⟨c,closedLogQuadrantCoordinates_continuous k⟩)
  have val(i:ℕ)(u:U)(t:unitInterval):Y ⟨u.val,k*((i:ℝ)+t.val)⟩=G i (u,t):=by
    have spos:0≤(i:ℝ)+t.val:=add_nonneg i.cast_nonneg t.property.1
    have coords:c ⟨u.val,k*((i:ℝ)+t.val)⟩=(u,⟨(i:ℝ)+t.val,spos⟩):=by
      apply Prod.ext <;> apply Subtype.ext
      · exact max_eq_right u.property
      · change max 0 (k*((i:ℝ)+t.val)/k)=(i:ℝ)+t.val
        rw [mul_div_cancel_left₀ _ kn,max_eq_right spos]
    change F (swap (c ⟨u.val,k*((i:ℝ)+t.val)⟩))=_
    rw [coords]
    exact records i t u
  have phase(i:ℕ):Complex.exp (((k*(i:ℝ):ℝ):ℂ)*I)=1:=by
    induction i with
    | zero=>simp
    | succ i ih=>
      push_cast at ih ⊢
      rw [mul_add,add_mul,Complex.exp_add,ih,mul_one,period,one_mul]
  have mark(u v:U):
      ∃(i:ℕ)(t:unitInterval),i=⌊v.val⌋₊ ∧ v.val=(i:ℝ)+t.val ∧ F (v,u)=G i (u,t):=by
    let i:=⌊v.val⌋₊
    let t:unitInterval:=⟨v.val-i,sub_nonneg.mpr (Nat.floor_le v.property),by linarith only [Nat.lt_floor_add_one v.val]⟩
    have vt:(i:ℝ)+t.val=v.val:=by dsimp [t];ring
    have eq:(⟨(i:ℝ)+t.val,add_nonneg i.cast_nonneg t.property.1⟩:U)=v:=Subtype.ext vt
    exact ⟨i,t,rfl,vt.symm,eq ▸ records i t u⟩
  refine ⟨Y,?_,val,?_⟩
  · intro z
    obtain ⟨i,t,_,_,pt⟩:=mark (c z).1 (c z).2
    change F ((c z).2,(c z).1)∈Λ
    rw [pt];exact (all i _ _).1
  intro z zr zi
  let u:U:=(c z).1
  let v:U:=(c z).2
  have ur:u.val=z.re:=max_eq_right zr
  have vr:v.val=z.im/k:=max_eq_right zi
  obtain ⟨i,t,ni,vt,pt⟩:=mark u v
  have zs:z=⟨u.val,k*((i:ℝ)+t.val)⟩:=by
    apply Complex.ext
    · exact ur.symm
    · change z.im=k*((i:ℝ)+t.val)
      rw [←vt,vr,mul_div_cancel₀ _ kn]
  have nxt:z+k • I=⟨u.val,k*(((i+1:ℕ):ℝ)+t.val)⟩:=by rw [zs];apply Complex.ext <;> simp;ring
  have form:=all i u t
  have more:=all (i+1) u t
  rw [nxt,val,show Y z=G i (u,t) from zs ▸ val i u t]
  refine ⟨form.2.1.trans ?_,more.2.2.1.1,form.2.2.2,?_⟩
  · congr 1
    rw [zs]
    change Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)=Complex.exp ⟨u.val,k*((i:ℝ)+t.val)⟩
    have split:(⟨u.val,k*((i:ℝ)+t.val)⟩:ℂ)=((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)+((k*(i:ℝ):ℝ):ℂ)*I:=by apply Complex.ext <;> simp;ring
    rw [split,Complex.exp_add _ (((k*(i:ℝ):ℝ):ℂ)*I),phase,mul_one]
  · rw [←ur,←vr,←ni];exact form.2.2.1.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.matched_strictly_ordered_radial_turns_glue_to_a_single_logarithmic_quadrant_retaining_the_original_index_of_every_full_turn_and_every_seed_dependent_height_bound
