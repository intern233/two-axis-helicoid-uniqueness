import TwoAxisHelicoid.PaperTheTwoStandardSignedTransverseRaysBothCarryCompatibleGenuineLogarithmicSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
/-- A strictly order-preserving physical return, defined on a finite
central fiber, must leave a fixed central height interval in finitely
many steps. The step bound controls the point of first exit on either
side. -/
theorem monotone_returns_from_a_zero_height_seed_escape_a_finite_central_physical_fiber
    {X:Type*}(H:X→ℝ)(T:X→X)(o:X)(K:Set X)(fin:K.Finite)
    {a e:ℝ}(ap:0<a)(_ep:0≤e)(seed:H o=0)
    (inside:∀p,|H p|≤a→p∈K)
    (speed:∀p∈K,|H (T p)-H p|≤e)
    (move:H (T o)≠H o)
    (ordered:∀p∈K,∀q∈K,H p<H q→H (T p)<H (T q)):
    ∃n:ℕ,a< |H (T^[n] o)| ∧ |H (T^[n] o)|≤a+e ∧
      (∀j<n,|H (T^[j] o)|≤a):=by
  classical
  let h:=fun k:ℕ=>H (T^[k] o)
  have z:h 0=0:=seed
  have step(k:ℕ):h (k+1)=H (T (T^[k] o)):=congrArg H (Function.iterate_succ_apply' T k o)
  have exit:∃k:ℕ,a< |h k|:=by
    by_contra! all
    have mem(k):T^[k] o∈K:=inside _ (all k)
    let f:ℕ→K:=fun k=>⟨T^[k] o,mem k⟩
    have noinj:¬Injective f:=by
      let _:Finite K:=fin.to_subtype
      intro inj
      let _:Finite ℕ:=Finite.of_injective f inj
      exact _root_.not_finite ℕ
    rcases lt_or_gt_of_ne move with down|up
    · have m(k:ℕ):h (k+1)<h k:=by
        induction k with
        | zero=>exact down
        | succ k ih=>
          rw [step (k+1),step k]
          exact ordered _ (mem _) _ (mem _) ih
      exact noinj (fun i j eq=>(strictAnti_nat_of_succ_lt m).injective (congrArg (fun a:K=>H a.1) eq))
    · have m(k:ℕ):h k<h (k+1):=by
        induction k with
        | zero=>exact up
        | succ k ih=>
          rw [step (k+1),step k]
          exact ordered _ (mem _) _ (mem _) ih
      exact noinj (fun i j eq=>(strictMono_nat_of_lt_succ m).injective (congrArg (fun a:K=>H a.1) eq))
  let n:=Nat.find exit
  have gone:a< |h n|:=Nat.find_spec exit
  have before(j:ℕ)(jn:j<n):|h j|≤a:=le_of_not_gt (Nat.find_min exit jn)
  have nz:n≠0:=by intro eq;rw [eq,z,abs_zero] at gone;exact ap.not_gt gone
  obtain ⟨k,kq⟩:=Nat.exists_eq_succ_of_ne_zero nz
  have prev:k<n:=kq ▸ Nat.lt_succ_self k
  have lim:=speed _ (inside _ (before k prev))
  have inc:|h n-h k|≤e:=by rw [kq,step];exact lim
  have bound:|h n|≤a+e:=calc
    |h n|=|(h n-h k)+h k|:=by rw [sub_add_cancel]
    _≤|h n-h k|+|h k|:=abs_add_le _ _
    _≤a+e:=by linarith only [inc,before k prev]
  exact ⟨n,gone,bound,before⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.monotone_returns_from_a_zero_height_seed_escape_a_finite_central_physical_fiber

