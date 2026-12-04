import TwoAxisHelicoid.PaperCompactBlowdownLiftsAtInfinity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology

theorem compact_lifts_globally_injective {X I M:Type*} [MetricSpace X] {K:Set X} {l:Filter I} (compact:IsCompact K)
    (π:I→X→M) (fib:∀ε>0,∀ᶠ j in l,∀x∈K,∀y∈K,π j x=π j y→dist x y<ε)
    (loc:∀x∈K,∃r>0,∀ᶠ j in l,InjOn (π j) (K∩ball x r)):∀ᶠ j in l,InjOn (π j) K:=by
  let P (j:I) (z:X×X):Prop:=z.1∈K→z.2∈K→π j z.1=π j z.2→z.1=z.2
  have localData (z:X×X) (m:z∈K×ˢK):∃r>0,∀ᶠ j in l,∀w∈ball z r,P j w:=by
    obtain ⟨x,y⟩:=z
    rcases eq_or_ne x y with rfl|ne
    · obtain ⟨r,rp,data⟩:=loc x m.1
      refine ⟨r,rp,?_⟩
      filter_upwards [data] with j inj
      intro w close k1 k2 eq
      have both:=max_lt_iff.mp (show max (dist w.1 x) (dist w.2 x)<r from close)
      exact inj ⟨k1,both.1⟩ ⟨k2,both.2⟩ eq
    · let ρ:=dist x y/4
      have dp:0<dist x y:=dist_pos.mpr ne
      have rp:0<ρ:=div_pos dp (by norm_num)
      refine ⟨ρ,rp,?_⟩
      filter_upwards [fib ρ rp] with j small
      intro w close k1 k2 eq
      have both:=max_lt_iff.mp (show max (dist w.1 x) (dist w.2 y)<ρ from close)
      have step:=dist_triangle x w.1 w.2
      rw [dist_comm x w.1] at step
      have tri:=dist_triangle x w.2 y
      have short:=small _ k1 _ k2 eq
      exfalso;dsimp [ρ] at *;linarith [both.1,both.2]
  obtain ⟨U,_,kU,ev⟩:=compact_eventual_physical_neighborhood (compact.prod compact) P localData
  filter_upwards [ev] with j h
  intro x hx y hy eq
  exact h (x,y) (kU ⟨hx,hy⟩) hx hy eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_lifts_globally_injective
