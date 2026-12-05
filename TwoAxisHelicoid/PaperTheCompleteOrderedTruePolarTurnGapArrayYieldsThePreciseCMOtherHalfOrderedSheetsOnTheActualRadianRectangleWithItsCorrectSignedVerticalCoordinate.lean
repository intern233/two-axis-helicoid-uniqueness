import TwoAxisHelicoid.PaperEveryActualNonzeroFlatLevelCurvatureColumnHasOneSignedOddMultiplicityWhoseFullOrderedArrayOfTrueMaterialInterleavingGraphsExhaustsEveryTurnGapOnEveryCompactPolarRectangle
import TwoAxisHelicoid.OtherHalfLemmaA
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem an_entire_turn_gap_of_ordered_true_polar_heights_gives_the_exact_colding_minicozzi_ordered_sheets_with_decreasing_radian_turn_separation_and_the_same_number_of_material_sheets
    {lo hi B:ℝ}(lp:0<lo)(lh:lo<hi)(Bp:0<B){e:ℝ}(sign:e=1 ∨ e= -1)(c:ℝ){j:ℕ}
    (H:ℝ×ℝ→ℝ)(HC:ContinuousOn H (Icc lo hi ×ˢ Icc 0 (B+1))):
    let K:=Icc lo hi ×ˢ Icc 0 B
    let α:=fun x:ℝ×ℝ=>(x.1,x.2/(2*Real.pi))
    ∀g:Fin j→C(K,ℝ),
      (∀k:K,let l:=H k.val
        let h:=H (k.val.1,k.val.2+1)
        ((e=1 ∧ l<h) ∨ (e= -1 ∧ h<l)) ∧ StrictMono (fun i=>g i k) ∧ ∀i:Fin j,g i k∈Ioo (min l h) (max l h)) →
      ∃(u:ℝ×ℝ→ℝ)(v:Fin j→ℝ×ℝ→ℝ),OtherHalfOrderedSheets lo hi 0 (2*Real.pi*B) u v ∧
        (∀x,u x= -e*(H (α x)-c)) ∧ ∀i:Fin j,∀x∈otherHalfBandStrip lo hi 0 (2*Real.pi*B),
          ∃k:K,k.val=α x ∧ v i x= -e*(g (if e=1 then i else i.rev) k-c):=by
  classical
  intro K α g data
  let D:=Icc lo hi ×ˢ Icc (0:ℝ) (B+1)
  let sub:=otherHalfBandStrip lo hi 0 (2*Real.pi*B)
  have tp:=Real.two_pi_pos
  let u:=fun x:ℝ×ℝ=> -e*(H (α x)-c)
  let Id:=fun i:Fin j=>if e=1 then i else i.rev
  let v:=fun (i:Fin j)(x:ℝ×ℝ)=>if hx:α x∈K then -e*(g (Id i) ⟨α x,hx⟩-c) else 0
  have mapK(x:ℝ×ℝ)(hx:x∈sub):α x∈K:=by
    refine ⟨⟨hx.1.1.le,hx.1.2.le⟩,div_nonneg hx.2.1.le tp.le,?_⟩
    exact (div_le_iff₀ tp).mpr (by linarith only [hx.2.2])
  have mapD(x:ℝ×ℝ)(hx:x∈Icc lo hi ×ˢ Icc 0 (2*Real.pi*B+2*Real.pi)):α x∈D:=by
    refine ⟨hx.1,div_nonneg hx.2.1 tp.le,(div_le_iff₀ tp).mpr ?_⟩
    linarith only [hx.2.2]
  have plus(x t:ℝ):α (x,t+2*Real.pi)=(x,t/(2*Real.pi)+1):=by
    change (x,(t+2*Real.pi)/(2*Real.pi))=_
    rw [add_div,div_self tp.ne']
  have ac:Continuous α:=by dsimp [α];fun_prop
  have uc:ContinuousOn u (Icc lo hi ×ˢ Icc 0 (2*Real.pi*B+2*Real.pi)):=
    continuousOn_const.mul ((HC.comp ac.continuousOn (fun x hx=>mapD x hx)).sub continuousOn_const)
  have repr(i:Fin j)(x:ℝ×ℝ)(hx:x∈sub):v i x= -e*(g (Id i) ⟨α x,mapK x hx⟩-c):=by simp only [v,dite_eq_left (mapK x hx)]
  have cd:Continuous (fun x:sub=>(⟨α x.val,mapK _ x.property⟩:K)):=(ac.comp continuous_subtype_val).subtype_mk _
  refine ⟨u,v,?_,fun _=>rfl,fun i x hx=>⟨⟨α x,mapK _ hx⟩,rfl,repr _ _ hx⟩⟩
  constructor
  · refine ⟨lp,lh,mul_pos tp Bp,uc,?_⟩
    intro r hr θ hθ
    let k:K:=⟨(r,θ/(2*Real.pi)),hr,div_nonneg hθ.1 tp.le,(div_le_iff₀ tp).mpr (by linarith only [hθ.2])⟩
    change -e*(H (α (r,θ+2*Real.pi))-c)< -e*(H k.val-c)
    rw [plus]
    rcases (data k).1 with ⟨eq,up⟩|⟨eq,down⟩
    · change H k.val<H (r,θ/(2*Real.pi)+1) at up
      rw [eq];linarith only [up]
    · change H (r,θ/(2*Real.pi)+1)<H k.val at down
      rw [eq];linarith only [down]
  · intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    have cont:Continuous (fun x:sub=> -e*(g (Id i) ⟨α x.val,mapK _ x.property⟩-c)):=continuous_const.mul (((g _).continuous.comp cd).sub continuous_const)
    exact cont.congr (fun x=>(repr i x.val x.property).symm)
  · intro i x hx
    let k:K:=⟨α x,mapK x hx⟩
    have mid: g (Id i) k∈Ioo (min (H k.val) (H (k.val.1,k.val.2+1))) (max (H k.val) (H (k.val.1,k.val.2+1))):=(data k).2.2 _
    change -e*(H (α (x.1,x.2+2*Real.pi))-c)<v i x ∧ v i x< -e*(H (α x)-c)
    rw [plus,repr i x hx]
    change -e*(H (k.val.1,k.val.2+1)-c)< -e*(g (Id i) k-c) ∧ -e*(g (Id i) k-c)< -e*(H k.val-c)
    rcases (data k).1 with ⟨eq,up⟩|⟨eq,down⟩
    · rw [min_eq_left up.le,max_eq_right up.le] at mid
      rw [eq];constructor <;> linarith only [mid.1,mid.2]
    · rw [min_eq_right down.le,max_eq_left down.le] at mid
      rw [eq];constructor <;> linarith only [mid.1,mid.2]
  · intro i h ih x hx
    let k:K:=⟨α x,mapK x hx⟩
    rw [repr h x hx,repr i x hx]
    change -e*(g (Id h) k-c)< -e*(g (Id i) k-c)
    rcases sign with eq|eq
    · have inc:= (data k).2.1 ih
      simpa only [Id,eq,ite_true] using (show -(1:ℝ)*(g h k-c)< -1*(g i k-c) by linarith only [inc])
    · have rev : h.rev < i.rev := Fin.rev_lt_rev.mpr ih
      have inc: g h.rev k<g i.rev k:=(data k).2.1 rev
      have ne:e≠1:=by rw [eq];norm_num
      change -e*(g (if e=1 then h else h.rev) k-c)< -e*(g (if e=1 then i else i.rev) k-c)
      rw [ite_eq_right ne,ite_eq_right ne,eq,neg_neg,one_mul,one_mul]
      linarith only [inc]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_turn_gap_of_ordered_true_polar_heights_gives_the_exact_colding_minicozzi_ordered_sheets_with_decreasing_radian_turn_separation_and_the_same_number_of_material_sheets
