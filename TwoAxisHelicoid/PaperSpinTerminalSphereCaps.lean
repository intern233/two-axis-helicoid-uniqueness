import TwoAxisHelicoid.PaperSpinTerminalSphereDiffeomorphism
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

def spinSignedTerminalRoot (g:ℕ) (s:Bool) (x:ℂ):ℂ:=if s then spinTerminalRoot g x else -spinTerminalRoot g x

theorem spinSignedTerminalRoot_good (g:ℕ) (s:Bool) {x:ℂ} (hx:x.re<2*(g:ℝ)):
    AnalyticAt ℂ (spinSignedTerminalRoot g s) x ∧ spinSignedTerminalRoot g s x≠0 ∧
      spinSignedTerminalRoot g s x^2=x-2*(g:ℂ):=by
  obtain ⟨h,n,q⟩:=spin_terminal_root_good hx
  cases s
  · exact ⟨h.neg,neg_ne_zero.mpr n,(neg_sq _).trans q⟩
  · exact ⟨h,n,q⟩

def spinTerminalCapChart (g:ℕ) (s:Bool):PartialDiffeomorph Cp Cp ℂ ℂ ω:=by
  let C:=spinStandardOuterCenter g
  let X:=spinTerminalBase g
  let f:=spinSignedTerminalRoot g s
  let pos:Set ℂ:={x|x.re<2*(g:ℝ)}
  let L:Set ℂ:={v|X v∈pos ∧ v≠ -f (X v)}
  let A:Set ℂ:={z|z+C∈pos}
  have hx (v):AnalyticAt ℂ X v:=(analyticAt_id.pow 2).add analyticAt_const
  have cX:Continuous X:=continuous_iff_continuousAt.mpr (fun z=>(hx z).continuousAt)
  have pOpen:IsOpen pos:=isOpen_lt Complex.continuous_re continuous_const
  have inv x (h:x∈pos):X (f x)=x:=by
    change (f x)^2+2*(g:ℂ)=x
    rw [(spinSignedTerminalRoot_good g s h).2.2,sub_add_cancel]
  have Lopen:IsOpen L:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro v ⟨p,ne⟩
    have cf:=((spinSignedTerminalRoot_good g s p).1.continuousAt.comp (f:=X) cX.continuousAt).neg
    filter_upwards [cX.continuousAt (pOpen.mem_nhds p),(continuousAt_id.prodMk cf)
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds ne)] with z a b using ⟨a,b⟩
  refine { toFun:=fun v=>X v-C
           invFun:=fun t=>f (t+C)
           source:=L
           target:=A
           open_source:=Lopen
           open_target:=pOpen.preimage (continuous_id.add continuous_const)
           map_source':=?_
           map_target':=?_
           left_inv':=?_
           right_inv':=?_
           contMDiffOn_toFun:=?_
           contMDiffOn_invFun:=?_ }
  · intro v hv
    change X v-C+C∈pos
    rw [sub_add_cancel];exact hv.1
  · intro t ht
    change X (f (t+C))∈pos ∧ f (t+C)≠ -f (X (f (t+C)))
    rw [inv _ ht]
    refine ⟨ht,?_⟩
    intro eq
    apply (spinSignedTerminalRoot_good g s ht).2.1
    change f (t+C)=0
    linear_combination eq/2
  · intro v hv
    rw [sub_add_cancel]
    have q:(f (X v))^2=v^2:=by rw [(spinSignedTerminalRoot_good g s hv.1).2.2];dsimp [X,spinTerminalBase];ring
    exact (((sq_eq_sq_iff_eq_or_eq_neg.mp q.symm).resolve_right hv.2)).symm
  · intro t ht
    rw [inv _ ht,add_sub_cancel_right]
  · exact fun v _=>((hx v).sub analyticAt_const).contDiffAt.contMDiffAt.contMDiffWithinAt
  · exact fun t ht=>((spinSignedTerminalRoot_good g s ht).1.comp (f:=fun t:ℂ=>t+C) (analyticAt_id.add analyticAt_const)).contDiffAt.contMDiffAt.contMDiffWithinAt

def spinTerminalSphereCap (g:ℕ) (s:Bool):PartialDiffeomorph Cp Cp SpinRiemannSphere ℂ ω:=
  (spinMaximalAnalyticChart SpinRiemannSphere.plane SpinRiemannSphere.plane_maximal).trans (spinTerminalCapChart g s)

theorem spinTerminalCap_margin {g:ℕ} {t:ℂ} (h:‖t‖ ≤ spinStandardOuterRadius g+1/8):(t+spinStandardOuterCenter g).re<2*(g:ℝ):=by
  simp only [spinStandardOuterCenter,Complex.add_re,Complex.sub_re] 
  have le:= (abs_le.mp (Complex.abs_re_le_norm t)).2
  dsimp [spinStandardOuterRadius] at h
  norm_num
  linarith

def spinTerminalSphereDisk (g:ℕ) (s:Bool):SpinParamDisk SpinRiemannSphere:=
  .ofHolomorphic (spinTerminalSphereCap g s) (r:=spinStandardOuterRadius g+1/8)
    (by dsimp [spinStandardOuterRadius];positivity) (by
      intro t ht
      exact ⟨spinTerminalCap_margin (by simpa only [mem_closedBall,dist_zero_right] using ht),mem_univ _⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTerminalCapChart
#print axioms TwoAxisHelicoid.Paper.spinTerminalSphereDisk
