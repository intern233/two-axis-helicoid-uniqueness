import TwoAxisHelicoid.PaperSpinCollarTriangularDiffeomorphism
import TwoAxisHelicoid.PaperSpinUniformScaledDiskCutoff

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "R2" => ℝ × ℝ
local notation "I2" => 𝓘(ℝ,R2)

theorem spinCollar_angular_extension (f:R2→ℝ) {e:ℝ} (ep:0<e)
    (sf:∀p:R2,|p.2|<e→ContDiffAt ℝ ∞ f p)
    (pos:∀r:ℝ,|r|<e→∀x:ℝ,0<deriv (fun u:ℝ=>f (u,r)) x)
    (shift:∀r:ℝ,|r|<e→∀x:ℝ,f (x+1,r)=f (x,r)+1):
    ∃(K:R2 ≃ₘ^∞⟮I2,I2⟯ R2), (∀p,(K p).2=p.2) ∧ (∀m p,K (spinCylinderTranslate m p)=spinCylinderTranslate m (K p)) ∧
      (∀p:R2,|p.2|≤e/4→K p=(f p,p.2)) ∧ (∀p:R2,e/2≤|p.2|→K p=p) := by
  let b:ContDiffBump (0:ℝ):=⟨e/4,e/2,by linarith,by linarith⟩
  let clip (r:ℝ):=b r*r
  have cs:ContDiff ℝ ∞ clip:=b.contDiff.mul contDiff_id
  have outside (r:ℝ) (hr:e/2≤|r|):b r=0:=b.zero_of_le_dist (by simpa only [dist_zero_right,Real.norm_eq_abs] using hr)
  have inside (r:ℝ):|clip r|<e:=by
    by_cases h:e/2≤|r|
    · simp [clip,outside r h,ep]
    · change |b r*r|<e
      rw [abs_mul,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt (by linarith [lt_of_not_ge h])
  let angle (p:R2):=(1-b p.2)*p.1+b p.2*f (p.1,clip p.2)
  have sm:ContDiff ℝ ∞ angle:=by
    have sb:ContDiff ℝ ∞ (fun p:R2=>b p.2):=b.contDiff.comp contDiff_snd
    have param:ContDiff ℝ ∞ (fun p:R2=>(p.1,clip p.2)):=contDiff_fst.prodMk (cs.comp contDiff_snd)
    have sx:ContDiff ℝ ∞ (fun p:R2=>f (p.1,clip p.2)):=contDiff_iff_contDiffAt.mpr (fun p=>(sf _ (inside p.2)).comp p param.contDiffAt)
    exact ((contDiff_const.sub sb).mul contDiff_fst).add (sb.mul sx)
  have next (r x:ℝ):angle (x+1,r)=angle (x,r)+1:=by
    dsimp [angle]
    rw [shift _ (inside r) x];ring
  have inc (r x:ℝ):0<deriv (fun u:ℝ=>angle (u,r)) x:=by
    let F (u:ℝ):=f (u,clip r)
    have sd:ContDiffAt ℝ ∞ F x:=(sf _ (inside r)).comp x (contDiffAt_id.prodMk contDiffAt_const)
    have df:HasDerivAt (fun u:ℝ=>angle (u,r)) ((1-b r)+b r*deriv F x) x:=by
      convert! ((hasDerivAt_id' x).const_mul (1-b r)).add ((sd.differentiableAt (by simp)).hasDerivAt.const_mul (b r)) using 1
      ring
    rw [df.deriv]
    rcases b.nonneg (x:=r) |>.eq_or_lt with z|q
    · rw [←z];norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr b.le_one) (mul_pos q (pos _ (inside r) x))
  let C (r:ℝ):SpinPositiveCircleCoordinate:=⟨fun x=>angle (x,r),sm.comp (contDiff_id.prodMk contDiff_const),inc r,next r⟩
  let K:=spinAngularDiffeomorphism sm (fun r x=>(inc r x).ne') (fun r=>(C r).bijective_angle)
  have value (p:R2):K p=(angle p,p.2):=rfl
  refine ⟨K,fun _=>rfl,?_,?_,?_⟩
  · intro m p
    exact Prod.ext ((C p.2).lift_int_shift p.1 m) rfl
  · rintro ⟨x,r⟩ h
    have h1:b r=1:=b.one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using h)
    rw [value];simp [angle,clip,h1]
  · rintro ⟨x,r⟩ h
    rw [value];simp [angle,outside r h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_angular_extension
