import TwoAxisHelicoid.PaperCutLeafGlobalAngle
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology

/-- Ordered continuation of one complete turn. The real angle changes
by a fixed nonzero amount on each turn. At a positive limiting height it
would be continuous on the common fiber, so the decreasing lifts converge
uniformly to zero. -/
theorem successive_periodic_lifts_with_real_angle
    (V:C(unitInterval,ℝ)→Prop) (G:unitInterval→ℝ→ℝ) {α C δ:ℝ} (nz:α≠0)
    (seam:∀u,G 1 u=G 0 u)
    (angle:∀f,V f→∀t,G t (f t)=G 0 (f 0)+α*(t:ℝ))
    (bounds:∀f,V f→∀t,0<f t ∧ f t≤C*f 0)
    (cont:∀ (F:ℕ→C(unitInterval,ℝ)),(∀n,V (F n))→∀ a:ℝ,0<a→
       Tendsto (fun n=>F n 0) atTop (𝓝 a)→ Tendsto (fun n=>G 0 (F n 0)) atTop (𝓝 (G 0 a)))
    (seed:C(unitInterval,ℝ)) (valid:V seed) (low:seed 0<δ) (dec:seed 1<seed 0)
    (extend:∀f,V f→f 1<δ→∃g:C(unitInterval,ℝ),V g ∧ g 0=f 1) :
    ∃ F:ℕ→C(unitInterval,ℝ),F 0=seed ∧ (∀n,V (F n)) ∧
      (∀n,F (n+1) 0=F n 1) ∧ StrictAnti (fun n=>F n 0) ∧
      ∀ ε:ℝ,0<ε→∀ᶠ n in atTop,∀t,F n t<ε := by
  let D:={f:C(unitInterval,ℝ) // V f ∧ f 0<δ ∧ f 1<f 0}
  let start:D:=⟨seed,valid,low,dec⟩
  have next(v:D):∃w:D,w.val 0=v.val 1:=by
    obtain ⟨g,vg,g0⟩ := extend v.val v.property.1 (v.property.2.2.trans v.property.2.1)
    have inc : G 0 (g 0)=G 0 (v.val 0)+α := by
      rw [g0,←seam]
      simpa using angle v.val v.property.1 1
    have diff(t:unitInterval):g t≠v.val t:=by
      intro eq
      have a:=angle g vg t
      have b:=angle v.val v.property.1 t
      rw [eq,inc] at a
      apply nz
      linarith
    have lt:g 1<v.val 1:=by
      by_contra! le
      obtain ⟨t,eq⟩:=intermediate_value_univ₂ g.continuous v.val.continuous
        (g0 ▸ v.property.2.2.le) le
      exact diff t eq
    exact ⟨⟨g,vg,g0 ▸ v.property.2.2.trans v.property.2.1,g0 ▸ lt⟩,g0⟩
  choose step fit using next
  let u:ℕ→D:=fun n=>Nat.rec start (fun _=>step) n
  let F:ℕ→C(unitInterval,ℝ):=fun n=>(u n).val
  have join(n:ℕ):F (n+1) 0=F n 1:=fit (u n)
  have all(n:ℕ):V (F n):=(u n).property.1
  have anti:StrictAnti (fun n=>F n 0):=strictAnti_nat_of_succ_lt fun n=>by
    change F (n+1) 0<F n 0
    rw [join];exact (u n).property.2.2
  let a:=⨅ n,F n 0
  have lim:Tendsto (fun n=>F n 0) atTop (𝓝 a):=tendsto_atTop_ciInf anti.antitone
    ⟨0,by rintro _ ⟨n,rfl⟩;exact (bounds _ (all n) 0).1.le⟩
  have nonneg:0≤a:=ge_of_tendsto' lim (fun n=>(bounds _ (all n) 0).1.le)
  have zero:a=0:=by
    by_contra ne
    have gl:=cont F all a (lt_of_le_of_ne nonneg (Ne.symm ne)) lim
    have top:Tendsto (fun n:ℕ=>n+1) atTop atTop:=tendsto_atTop_mono (fun n=>Nat.le_succ n) tendsto_id
    have shifted:Tendsto (fun n=>G 0 (F (n+1) 0)-G 0 (F n 0)) atTop (𝓝 0):=by
      simpa only [Function.comp_apply,sub_self] using (gl.comp top).sub gl
    have stepAngle(n:ℕ):G 0 (F (n+1) 0)-G 0 (F n 0)=α:=by
      rw [join,←seam (F n 1),angle _ (all n)]; simp
    have bad:Tendsto (fun _:ℕ=>α) atTop (𝓝 0):=by simpa only [stepAngle] using shifted
    exact nz (tendsto_nhds_unique tendsto_const_nhds bad)
  rw [zero] at lim
  refine ⟨F,rfl,all,join,anti,?_⟩
  intro ε ep
  have klim:Tendsto (fun n=>C*F n 0) atTop (𝓝 0):=by simpa using lim.const_mul C
  filter_upwards [klim (gt_mem_nhds ep)] with n hn t
  exact (bounds _ (all n) t).2.trans_lt hn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.successive_periodic_lifts_with_real_angle
