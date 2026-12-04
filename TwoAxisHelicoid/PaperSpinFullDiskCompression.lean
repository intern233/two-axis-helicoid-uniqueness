import TwoAxisHelicoid.PaperSpinLocalPlaneTranslations
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)

/-- Given two concentric nested disks, compress the whole inner closed disk
by one exact positive scalar, as small as prescribed, using a smooth
diffeomorphism fixed outside the outer disk. -/
theorem spin_full_disk_compression {a b e:ℝ} (ap:0<a) (ab:a<b) (ep:0<e):
    ∃ (H:ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ) (s:ℝ),0<s ∧ s<1 ∧ s*a<e ∧
      (∀x,‖x‖≤a→H x=s • x) ∧ (∀x,b≤‖x‖→H x=x) := by
  let k:ContDiffBump (0:ℂ):=⟨a,b,ap,ab⟩
  let f:=fun z:ℂ=>k z • z
  have sk:ContDiff ℝ ∞ (k:ℂ→ℝ):=k.contDiff
  have sf:ContDiff ℝ ∞ f:=sk.smul contDiff_id
  have comp:HasCompactSupport f:=k.hasCompactSupport.smul_right
  obtain ⟨C,lim⟩:=comp.fderiv (𝕜:=ℝ) |>.exists_bound_of_continuous (sf.continuous_fderiv (by simp))
  let D:=max C 1
  have one:1≤D:=le_max_right _ _
  have Cp:0<D:=zero_lt_one.trans_le one
  let t:=1/(2*D)
  have tp:0<t:=by dsimp [t];positivity
  have ts:t<1:=by dsimp [t];rw [div_lt_one (by positivity)];linarith
  let g:=fun z=>(-t) • f z
  have sg:ContDiff ℝ ∞ g:=(((-t) • ContinuousLinearMap.id ℝ ℂ).contDiff.comp sf)
  have bd z:‖fderiv ℝ g z‖≤1/2:=by
    have eq:fderiv ℝ g z=(-t) • fderiv ℝ f z:=((sf.differentiable (by simp) z).hasFDerivAt.const_smul (-t)).fderiv
    rw [eq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos tp]
    calc _≤t*D:=mul_le_mul_of_nonneg_left ((lim z).trans (le_max_left _ _)) tp.le
         _=1/2:=by dsimp [t];field_simp
  let F:=spinSmallDisplacement g sg bd
  have c0:0<1-t:=sub_pos.mpr ts
  have c1:1-t<1:=by linarith
  have inner (z:ℂ) (h:‖z‖≤a):F z=(1-t) • z:=by
    have eq:k z=1:=k.one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right] using h)
    change z+(-t) • (k z • z)=_
    rw [eq,one_smul,sub_smul,one_smul,neg_smul,sub_eq_add_neg]
  have outer (z:ℂ) (h:b≤‖z‖):F z=z:=by
    have eq:k z=0:=k.zero_of_le_dist (by simpa only [dist_zero_right] using h)
    change z+(-t) • (k z • z)=z
    rw [eq,zero_smul,smul_zero,add_zero]
  let iter:ℕ→ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ:=fun n=>Nat.rec (Diffeomorph.refl Rp ℂ ∞) (fun _ H=>H.trans F) n
  have act (n:ℕ):(∀x,‖x‖≤a→iter n x=(1-t)^n • x) ∧ (∀x,b≤‖x‖→iter n x=x):=by
    induction n with
    | zero=>exact ⟨fun x _=>by change x=(1-t)^0 • x;simp,fun _ _=>rfl⟩
    | succ n ih=>
      constructor
      · intro x hx
        have ns:‖(1-t)^n • x‖≤a:=by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg c0.le _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ c0.le c1.le)).trans hx
        change F (iter n x)=_
        rw [ih.1 x hx,inner _ ns,smul_smul,pow_succ,mul_comm (1-t)]
      · intro x hx
        exact (congrArg F (ih.2 x hx)).trans (outer x hx)
  have tend:=tendsto_pow_atTop_nhds_zero_of_lt_one c0.le c1
  have sm:∀ᶠ n:ℕ in atTop,(1-t)^n*a<e:=by
    have lim':Tendsto (fun n:ℕ=>(1-t)^n*a) atTop (𝓝 (0*a)):=tend.mul_const a
    simp only [zero_mul] at lim'
    exact lim' (Iio_mem_nhds ep)
  obtain ⟨n,hn,hp⟩:=(sm.and (eventually_ge_atTop 1)).exists
  exact ⟨iter n,(1-t)^n,pow_pos c0 _,pow_lt_one₀ c0.le c1 (by omega),hn,act n⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_full_disk_compression
