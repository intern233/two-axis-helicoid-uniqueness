import TwoAxisHelicoid.PaperGlueRadialTimeStrips

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Compact radial continuation for an entire transverse family.  The
admission predicate can include local chart regularity, height bounds and
the exact polar projection; it is imposed on the actual material points. -/
theorem uniform_short_continuous_advances_of_every_admissible_material_row_fill_the_entire_finite_physical_radial_rectangle
    {T M:Type*}[TopologicalSpace T][TopologicalSpace M](A:ℝ→T→M→Prop)
    {R ρ:ℝ}(rp:1<R)(pos:0<ρ)(base:C(T,M))(start:∀y,A 1 y (base y))
    (step:∀c∈Icc (1:ℝ) R,∀e∈Ioc c R,e-c≤ρ → ∀row:C(T,M),
      (∀y,A c y (row y))→∃G:C(unitInterval×T,M),(∀y,G (0,y)=row y) ∧
        ∀(t:unitInterval)(y:T),A (c+(t:ℝ)*(e-c)) y (G (t,y))):
    ∃F:C(ℝ×T,M),(∀y,F (1,y)=base y) ∧ ∀r∈Icc (1:ℝ) R,∀y,A r y (F (r,y)):=by
  obtain ⟨N,nn⟩:=exists_nat_gt ((R-1)/ρ)
  have np:0<(N:ℝ):=(div_pos (sub_pos.mpr rp) pos).trans nn
  let w:=(R-1)/N
  have wp:0<w:=div_pos (sub_pos.mpr rp) np
  have small:w≤ρ:=by
    apply (div_le_iff₀ np).2
    have B:=(div_lt_iff₀ pos).mp nn
    linarith only [B, mul_comm (N:ℝ) ρ]
  let cut(j:ℕ):ℝ:=1+(j:ℝ)*w
  have last:cut N=R:=by dsimp [cut,w];field_simp;ring
  have one(j:ℕ):1≤cut j:=by dsimp [cut];linarith only [mul_nonneg j.cast_nonneg wp.le]
  have add(j:ℕ):cut (j+1)=cut j+w:=by dsimp [cut];push_cast;ring
  have le(j:ℕ)(hj:j≤N):cut j≤R:=by
    rw [←last]
    have jj:(j:ℝ)≤(N:ℝ):=by exact_mod_cast hj
    dsimp only [cut];linarith only [mul_le_mul_of_nonneg_right jj wp.le]
  have stage(j:ℕ)(hj:j≤N):∃F:C(ℝ×T,M),(∀y,F (1,y)=base y) ∧ ∀r∈Icc (1:ℝ) (cut j),∀y,A r y (F (r,y)):=by
    induction j with
    | zero =>
      refine ⟨base.comp ⟨Prod.snd,continuous_snd⟩,fun _=>rfl,?_⟩
      intro r hr y
      have e:r=1:=le_antisymm (by simpa [cut] using hr.2) hr.1
      subst r;exact start y
    | succ j ih =>
      obtain ⟨F,origin,old⟩:=ih (Nat.le_of_succ_le hj)
      let row:C(T,M):=⟨fun y=>F (cut j,y),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      obtain ⟨G,g0,law⟩:=step (cut j) ⟨one j,le j (Nat.le_of_succ_le hj)⟩ (cut (j+1))
        ⟨by rw [add];linarith,le _ hj⟩ (by rw [add,add_sub_cancel_left];exact small) row (old _ ⟨one j,le_rfl⟩)
      let t(r:ℝ):unitInterval:=projIcc (0:ℝ) 1 zero_le_one ((r-cut j)/w)
      have tc:Continuous t:=continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const w)
      have atCut:t (cut j)=0:=by simp [t]
      let newer:=fun z:ℝ×T=>G (t z.1,z.2)
      have cont:Continuous newer:=G.continuous.comp ((tc.comp continuous_fst).prodMk continuous_snd)
      let joined:=fun z:ℝ×T=>if z.1≤cut j then F z else newer z
      have jc:Continuous joined:=F.continuous.if_le cont continuous_fst continuous_const (by
        rintro ⟨r,y⟩ eq
        change r=cut j at eq
        subst r
        change F (cut j,y)=G (t (cut j),y)
        rw [atCut];exact (g0 y).symm)
      refine ⟨⟨joined,jc⟩,fun y=>(ite_eq_left (one j)).trans (origin y),?_⟩
      intro r hr y
      by_cases early:r≤cut j
      · exact (show A r y (joined (r,y)) by rw [show joined (r,y)=F (r,y) from ite_eq_left early];exact old r ⟨hr.1,early⟩ y)
      have late:=le_of_lt (not_le.mp early)
      have fraction:(r-cut j)/w∈Icc (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr late) wp.le,(div_le_iff₀ wp).2 (by rw [add] at hr;linarith [hr.2])⟩
      have tp:((t r):ℝ)=(r-cut j)/w:=congrArg Subtype.val (projIcc_of_mem zero_le_one fraction)
      have exactR:cut j+(t r:ℝ)*(cut (j+1)-cut j)=r:=by rw [add,add_sub_cancel_left,tp,div_mul_cancel₀ _ wp.ne'];ring
      change A r y (joined (r,y))
      rw [show joined (r,y)=G (t r,y) from ite_eq_right early]
      simpa only [exactR] using law (t r) y
  simpa only [last] using stage N le_rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_short_continuous_advances_of_every_admissible_material_row_fill_the_entire_finite_physical_radial_rectangle
