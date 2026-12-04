import TwoAxisHelicoid.PaperSpinMonotoneCollarClamp
import TwoAxisHelicoid.PaperSpinUniformCollarStrip
import TwoAxisHelicoid.PaperSpinCollarTriangularDiffeomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "R2" => ℝ × ℝ
local notation "I2" => 𝓘(ℝ,R2)

theorem spinCollar_radial_extension (f:R2→ℝ) {e:ℝ} (ep:0<e)
    (sf:∀p:R2,|p.2|<e→ContDiffAt ℝ ∞ f p)
    (pos:∀x r:ℝ,|r|<e→0<deriv (fun v:ℝ=>f (x,v)) r)
    (center:∀x:ℝ,f (x,0)=0)
    (shift:∀m:ℤ,∀p:R2,|p.2|<e→f (spinCylinderTranslate m p)=f p):
    ∃(a:ℝ),0<a ∧ ∃(K:R2 ≃ₘ^∞⟮I2,I2⟯ R2), (∀p,(K p).1=p.1) ∧ (∀m p,K (spinCylinderTranslate m p)=spinCylinderTranslate m (K p)) ∧
      (∀p:R2,|p.2|≤a→K p=(p.1,f p)) ∧ (∀p:R2,e≤|p.2|→K p=p) := by
  let b:ContDiffBump (0:ℝ):=⟨e/2,e,by linarith,by linarith⟩
  obtain ⟨C,bd⟩:=b.hasCompactSupport.deriv.exists_bound_of_continuous ((show ContDiff ℝ ∞ (b:ℝ→ℝ) from b.contDiff).continuous_deriv (by simp))
  let D:=max C 1
  have Dp:0<D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have bound (r:ℝ):|deriv (b:ℝ→ℝ) r|≤D:=(by simpa only [Real.norm_eq_abs] using (bd r) : |deriv (b:ℝ→ℝ) r|≤C).trans (le_max_left _ _)
  let η:=(2*D)⁻¹
  have ηp:0<η:=inv_pos.mpr (by positivity)
  let P (p:R2):Prop:=|p.2|<e ∧ |f p-p.2|<η
  have near (x:ℝ):∀ᶠ p in 𝓝 (x,(0:ℝ)),P p:=by
    have he:|(0:ℝ)|<e:=by simpa using ep
    have cn:ContinuousAt (fun p:R2=>|f p-p.2|) (x,0):=((sf _ he).continuousAt.sub continuous_snd.continuousAt).abs
    have hh:|f (x,0)-0|<η:=by simpa [center] using ηp
    exact ((continuous_snd.abs.continuousAt.eventually_lt continuousAt_const he).and (cn.eventually_lt continuousAt_const hh))
  obtain ⟨u,up,tube⟩:=spinCollar_uniform_strip near (fun m p h=>⟨h.1,by change |f (spinCylinderTranslate m p)-p.2|<η;rw [shift m p h.1];exact h.2⟩)
  let a:=min (u/2) (e/4)
  have ap:0<a:=lt_min (by linarith) (by linarith)
  have au:a<u:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ae:a≤e/4:=min_le_right _ _
  obtain ⟨g,gs,gb,gd,gid,gz⟩:=spinCollar_monotone_clamp ap
  let F (p:R2):=p.2+b p.2*(f (p.1,g p.2)-g p.2)
  have probe (x r:ℝ):P (x,g r):=tube _ ((gb r).trans_lt au)
  have joint:ContDiff ℝ ∞ (fun p:R2=>f (p.1,g p.2)):=contDiff_iff_contDiffAt.mpr (fun p=>(sf _ (probe p.1 p.2).1).comp p (contDiff_fst.prodMk (gs.comp contDiff_snd)).contDiffAt)
  have sF:ContDiff ℝ ∞ F:=contDiff_snd.add ((b.contDiff.comp contDiff_snd).mul (joint.sub (gs.comp contDiff_snd)))
  have out (r:ℝ) (h:e≤|r|):b r=0:=b.zero_of_le_dist (by simpa only [dist_zero_right,Real.norm_eq_abs] using h)
  have eqout (x r:ℝ) (h:e≤|r|):F (x,r)=r:=by simp [F,out r h]
  have inc (x r:ℝ):0<deriv (fun v:ℝ=>F (x,v)) r:=by
    let B (v:ℝ):=f (x,v)
    have sb:ContDiffAt ℝ ∞ B (g r):=(sf _ (probe x r).1).comp _ (contDiffAt_const.prodMk contDiffAt_id)
    let slr:=deriv B (g r)
    let gr:=deriv g r
    let d:=f (x,g r)-g r
    have slope:HasDerivAt (fun v:ℝ=>F (x,v)) (1+(deriv (b:ℝ→ℝ) r*d+b r*(slr*gr-gr))) r:=by
      have dd:HasDerivAt (B ∘ g) (slr*gr) r:=(sb.differentiableAt (by simp)).hasDerivAt.comp r (gs.differentiable (by simp) r).hasDerivAt
      convert! (hasDerivAt_id' r).add ((((show ContDiff ℝ ∞ (b:ℝ→ℝ) from b.contDiff).differentiable (by simp) r).hasDerivAt).mul (dd.sub (gs.differentiable (by simp) r).hasDerivAt)) using 1
    rw [slope.deriv]
    by_cases small:|r|<e/2
    · have be:(b:ℝ→ℝ)=ᶠ[𝓝 r] fun _=>1:=b.eventuallyEq_one_of_mem_ball (by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using small)
      have br:b r=1:=be.self_of_nhds
      rw [be.deriv_eq,deriv_const,br,zero_mul,one_mul,zero_add]
      have hpos:0<slr:=pos x (g r) (probe x r).1
      rcases (gd r).1.eq_or_lt with zero|pp
      · change 0=gr at zero
        rw [←zero];norm_num
      · change 0<gr at pp
        linarith [mul_pos hpos pp,show gr≤1 from (gd r).2]
    · have zz:gr=0:=gz r (by linarith [le_of_not_gt small])
      rw [zz,mul_zero,sub_zero,mul_zero,add_zero]
      have wall:|d|<η:=(probe x r).2
      have smul:|deriv (b:ℝ→ℝ) r*d|<1:=by
        rw [abs_mul]
        calc _≤D*|d|:=mul_le_mul_of_nonneg_right (bound r) (abs_nonneg _)
             _<D*η:=mul_lt_mul_of_pos_left wall Dp
             _<1:=by dsimp [η];field_simp;linarith
      linarith [(abs_lt.mp smul).1]
  have bij (x:ℝ):Bijective (fun r:ℝ=>F (x,r)):=by
    refine ⟨(strictMono_of_deriv_pos (inc x)).injective,fun y=>mem_range_of_exists_le_of_exists_ge (sF.continuous.comp (continuous_const.prodMk continuous_id)) ?_ ?_⟩
    · refine ⟨min y (-e),?_⟩
      rw [eqout x _ (by rw [abs_of_nonpos (by linarith [min_le_right y (-e)])];linarith [min_le_right y (-e)])]
      exact min_le_left _ _
    · refine ⟨max y e,?_⟩
      rw [eqout x _ ((le_max_right _ _).trans (le_abs_self _))]
      exact le_max_left _ _
  let K:=spinTriangularDiffeomorphism sF (fun x r=>(inc x r).ne') bij
  have val (p:R2):K p=(p.1,F p):=rfl
  refine ⟨a/2,by linarith,K,fun _=>rfl,?_,?_,?_⟩
  · intro m p
    refine Prod.ext ?_ ?_
    · rfl
    change p.2+b p.2*(f (p.1+m,g p.2)-g p.2)=_
    rw [show f (p.1+m,g p.2)=f (p.1,g p.2) from shift m _ (probe _ _).1];rfl
  · rintro ⟨x,r⟩ h
    change |r|≤a/2 at h
    have b1:b r=1:=b.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs];change |r|≤e/2;linarith)
    rw [val];refine Prod.ext ?_ ?_
    · rfl
    change r+b r*(f (x,g r)-g r)=f (x,r)
    rw [gid r h,b1];ring
  · rintro ⟨x,r⟩ h;exact Prod.ext rfl (eqout x r h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_radial_extension
