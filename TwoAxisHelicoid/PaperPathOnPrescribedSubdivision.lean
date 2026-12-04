import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function unitInterval
open scoped unitInterval Topology

/-- Glue paths using a prescribed monotone subdivision of the real unit
interval. The path on a cell stays in the chosen segment even if consecutive
partition times coincide. Past the last vertex the result is constant. -/
theorem paths_glued_on_monotone_subdivision
    {P:Type*} [TopologicalSpace P] (t:ℕ→unitInterval) (mono:Monotone t)
    (p:unitInterval→P) (n:ℕ) (edges:∀ i,i<n → Path (p (t i)) (p (t (i+1)))) :
    ∃ F:C(unitInterval,P), F 0=p (t 0) ∧ (∀ s,t n≤s → F s=p (t n)) ∧
      ∀ i (hi:i<n) s,s∈Icc (t i) (t (i+1)) → F s∈range (edges i hi) := by
  classical
  induction n with
  | zero =>
    exact ⟨ContinuousMap.const _ (p (t 0)),rfl,fun _ _=>rfl,fun _ hi=>by omega⟩
  | succ n ih =>
    obtain ⟨F,start,tail,cells⟩:=ih (fun i hi=>edges i (by omega))
    let q:=edges n (by omega)
    have m:=mono (Nat.le_succ n)
    rcases m.eq_or_lt with same|strict
    · refine ⟨F,start,fun s hs=>by rw [←same] at hs ⊢;exact tail s hs,?_⟩
      intro i hi s hs
      rcases (show i≤n by omega).eq_or_lt with eq|prev
      · subst i
        have es:s=t n:=le_antisymm (hs.2.trans same.ge) hs.1
        refine ⟨0,?_⟩
        rw [es,tail _ le_rfl,Path.source]
      · exact cells i prev s hs
    · let g (s:unitInterval):unitInterval:=projIcc 0 1 zero_le_one
          (((s:ℝ)-(t n:ℝ))/((t (n+1):ℝ)-(t n:ℝ)))
      have pos:0<(t (n+1):ℝ)-(t n:ℝ):=sub_pos.mpr strict
      have cg:Continuous g:=continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)
      have g0:g (t n)=0:=by simp [g]
      have g1 (s:unitInterval) (hs:t (n+1)≤s):g s=1:=by
        apply projIcc_of_right_le
        rw [le_div_iff₀ pos,one_mul]
        exact sub_le_sub_right (show (t (n+1):ℝ)≤(s:ℝ) from hs) _
      let J (s:unitInterval):P:=if s≤t n then F s else q (g s)
      have cj:Continuous J:=F.continuous.if_le (q.continuous.comp cg) continuous_id continuous_const
        (fun s h=>by change s=t n at h;subst s;rw [g0,Path.source,tail _ le_rfl])
      refine ⟨⟨J,cj⟩,?_,?_,?_⟩
      · change (if (0:unitInterval)≤t n then F 0 else q (g 0))=_
        simpa only [ite_eq_left (show (0:unitInterval)≤t n from bot_le)] using start
      · intro s hs
        change (if s≤t n then F s else q (g s))=_
        rw [ite_eq_right (not_le.mpr (strict.trans_le hs)),g1 s hs,Path.target]
      · intro i hi s hs
        change (if s≤t n then F s else q (g s))∈_
        rcases (show i≤n by omega).eq_or_lt with eq|prev
        · subst i
          by_cases le:s≤t n
          · rw [ite_eq_left le,le_antisymm le hs.1,tail _ le_rfl]
            exact ⟨0,Path.source _⟩
          · rw [ite_eq_right le];exact ⟨g s,rfl⟩
        · rw [ite_eq_left (hs.2.trans (mono (by omega)))]
          exact cells i prev s hs
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paths_glued_on_monotone_subdivision
