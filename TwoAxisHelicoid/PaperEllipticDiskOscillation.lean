import TwoAxisHelicoid.PlanarDivergenceHarnack

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix MeasureTheory
open scoped Topology ContDiff Matrix

/-- Equal ellipticity bounds give a common relative modulus of oscillation
on the central unit disk of every sufficiently large planar disk. The
radius is independent of both the solution and its coefficients. -/
theorem planar_positive_solutions_large_disk_small_oscillation
    {lam Λ ε:ℝ} (lp:0<lam) (le:lam≤Λ) (ep:0<ε) :
    ∃R:ℝ,1<R ∧ ∀(A:ℂ→Matrix (Fin 2) (Fin 2) ℝ)(v:ℂ→ℝ),
      (∀i j,Measurable fun z=>A z i j) →
      (∀z∈ball (0:ℂ) R,∀ξ:Fin 2→ℝ,lam*(ξ 0^2+ξ 1^2)≤(A z *ᵥ ξ) ⬝ᵥ ξ) →
      (∀z∈ball (0:ℂ) R,∀i j,|A z i j|≤Λ) →
      ContDiffOn ℝ 1 v (ball (0:ℂ) R) → (∀z∈ball (0:ℂ) R,0<v z) →
      IsPlanarDivergenceWeakSolution A v (ball (0:ℂ) R) →
      ∀z∈closedBall (0:ℂ) 1,∀w∈closedBall (0:ℂ) 1,|v z-v w|<ε*v 0:=by
  let H:=max 2 (planarHarnackConstant lam Λ)
  have H2:2≤H:=le_max_left _ _
  have Hp:0<H:=by linarith
  have H1:1≤H:=by linarith
  let u:=1-H⁻¹
  have up:0≤u:=sub_nonneg.mpr (inv_le_one_of_one_le₀ H1)
  have us:u<1:=sub_lt_self _ (inv_pos.mpr Hp)
  have lim:Tendsto (fun j:ℕ=>(u^j)*H) atTop (𝓝 0):=by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one up us).mul_const H
  have eventual:∀ᶠ j:ℕ in atTop,u^j*H<ε:=lim (gt_mem_nhds ep)
  obtain ⟨n,decay⟩:=eventual.exists
  let rad(j:ℕ):ℝ:=4^j
  have radp(j:ℕ):0<rad j:=by dsimp [rad];positivity
  have grow:Monotone rad:=by intro i j le;exact pow_le_pow_right₀ (by norm_num) le
  let R:=4*rad n
  have Rbig:1<R:=by have := grow (Nat.zero_le n);change 4^0≤rad n at this;dsimp [R];linarith
  refine ⟨R,Rbig,?_⟩
  intro A v meas coerc bound smooth positive weak
  let Ω:=ball (0:ℂ) R
  have shiftWeak(c:ℝ):IsPlanarDivergenceWeakSolution A (fun z=>v z+c) Ω:=by
    intro φ sφ cφ supp
    simpa only [planarLiftGradient,fderiv_add_const] using weak φ sφ cφ supp
  have hann(j:ℕ)(jl:j≤n)(c:ℝ)(pos:∀z∈ball (0:ℂ) (3*rad j),0<v z+c)
      (z:ℂ)(hz:z∈closedBall (0:ℂ) (rad j))(w:ℂ)(hw:w∈closedBall (0:ℂ) (rad j)):
      v z+c≤H*(v w+c):=by
    have size:3*rad j<R:=by dsimp [R];linarith [grow jl,radp n]
    have subs:=closedBall_subset_ball (x:=(0:ℂ)) size
    have smaller:ball (0:ℂ) (3*rad j)⊆Ω:=(ball_subset_ball size.le)
    have half:closedBall (0:ℂ) (rad j)⊆ball 0 (3*rad j/2):=closedBall_subset_ball (by linarith [radp j])
    have wk:IsPlanarDivergenceWeakSolution A (fun z=>v z+c) (ball (0:ℂ) (3*rad j)) :=
      fun φ sφ cφ hφ=>shiftWeak c φ sφ cφ (hφ.trans smaller)
    have h:=planar_divergence_harnack isOpen_ball (by positivity : 0<3*rad j) subs meas lp le
      (fun t ht=>coerc t (smaller ht)) (fun t ht=>bound t (smaller ht)) (smooth.add contDiffOn_const)
      pos wk (half hz) (half hw)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos _ (ball_subset_ball (by linarith [radp j]) (half hw))).le)
  have reduce(j:ℕ)(jl:j≤n)(lo hi:ℝ)
      (levels:∀z∈closedBall (0:ℂ) (rad j),lo≤v z ∧ v z≤hi):
      ∃l h:ℝ,(∀z∈closedBall (0:ℂ) 1,l≤v z ∧ v z≤h) ∧ h-l≤u^j*(hi-lo):=by
    induction j generalizing lo hi with
    | zero => exact ⟨lo,hi,levels,by simp⟩
    | succ j ih =>
      have jr:j≤n:=Nat.le_trans (Nat.le_succ j) jl
      have size:rad j<R:=by dsimp [R];linarith [grow jr,radp n]
      have co:=smooth.continuousOn.mono (closedBall_subset_ball (x:=(0:ℂ)) size)
      have compact:=isCompact_closedBall (0:ℂ) (rad j)
      have some: (closedBall (0:ℂ) (rad j)).Nonempty:=⟨0,mem_closedBall_self (radp j).le⟩
      obtain ⟨a,ha,minimal⟩:=compact.exists_isMinOn some co
      obtain ⟨b,hb,maximal⟩:=compact.exists_isMaxOn some co
      have little:closedBall (0:ℂ) (rad j)⊆closedBall 0 (rad (j+1)):=closedBall_subset_closedBall (grow (Nat.le_succ j))
      have pert(e:ℝ)(ep:0<e):v b+(-lo+e)≤H*(v a+(-lo+e)):=by
        apply hann j jr _ _ b hb a ha
        intro z hz
        have big:z∈closedBall (0:ℂ) (rad (j+1)):=by
          apply ball_subset_closedBall
          apply ball_subset_ball _ hz
          dsimp [rad];rw [pow_succ];linarith [radp j,show 0≤(4:ℝ)^j by positivity]
        linarith [(levels z big).1]
      have shifted:v b-lo≤H*(v a-lo):=by
        have every : ∀ᶠ e:ℝ in 𝓝[>] 0,v b+(-lo+e)≤H*(v a+(-lo+e)) := by
          filter_upwards [self_mem_nhdsWithin] with e he using pert e he
        have hn:=le_of_tendsto_of_tendsto
          (f:=fun e:ℝ=>v b+(-lo+e)) (g:=fun e:ℝ=>H*(v a+(-lo+e)))
          (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (v b+(-lo+0))) from
            (by fun_prop : Continuous (fun e:ℝ=>v b+(-lo+e))).continuousAt.continuousWithinAt.tendsto)
          (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (H*(v a+(-lo+0)))) from
            (by fun_prop : Continuous (fun e:ℝ=>H*(v a+(-lo+e)))).continuousAt.continuousWithinAt.tendsto)
          every
        simpa [sub_eq_add_neg] using hn
      have contract:v b-v a≤u*(hi-lo):=by
        apply (mul_le_mul_iff_right₀ Hp).mp
        have upper:=mul_le_mul_of_nonneg_left (levels b (little hb)).2 (sub_nonneg.mpr H1)
        have id:H*u=H-1:=by dsimp [u];rw [mul_sub,mul_one,mul_inv_cancel₀ Hp.ne']
        rw [←mul_assoc,id];nlinarith
      obtain ⟨l,h,final,order⟩:=ih jr (v a) (v b) (fun z hz=>⟨minimal hz,maximal hz⟩)
      refine ⟨l,h,final,order.trans ?_⟩
      simpa only [pow_succ,mul_assoc] using (mul_le_mul_of_nonneg_left contract (pow_nonneg up j))
  have largeInside:ball (0:ℂ) (3*rad n)⊆Ω:=ball_subset_ball (by dsimp [R];linarith [radp n])
  have inc:closedBall (0:ℂ) (rad n)⊆Ω:=closedBall_subset_ball (by dsimp [R];linarith [radp n])
  have boundh(z:ℂ)(hz:z∈closedBall (0:ℂ) (rad n)):0≤v z ∧ v z≤H*v 0:=by
    refine ⟨(positive z (inc hz)).le,?_⟩
    simpa only [add_zero] using hann n le_rfl 0 (fun q hq=>by simpa using positive q (largeInside hq))
      z hz 0 (mem_closedBall_self (radp n).le)
  obtain ⟨l,h,range,bounds⟩:=reduce n le_rfl 0 (H*v 0) boundh
  have vp:0<v 0:=positive 0 (mem_ball_self (zero_lt_one.trans Rbig))
  intro z hz w hw
  apply lt_of_le_of_lt (abs_le.mpr ⟨by linarith [(range z hz).1,(range w hw).2],by linarith [(range z hz).2,(range w hw).1]⟩ :
    |v z-v w|≤h-l)
  apply bounds.trans_lt
  rw [sub_zero,←mul_assoc]
  exact mul_lt_mul_of_pos_right decay vp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planar_positive_solutions_large_disk_small_oscillation
