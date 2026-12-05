import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function MeasureTheory
open scoped ENNReal Topology

/-- Divergent marked geometric mass in every product neighborhood always gives a single
sequence of actual material points converging simultaneously in both factors. -/
theorem true_joint_angular_area_concentration_gives_an_actual_material_limit
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(d:OpenPartialHomeomorph M ℂ)
    (a:ℕ→ℝ)(l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop)(z:E3)(u:ℂ)
    (mass:∀V∈𝓝 u,z∈areaConcentrationSet (s.rescaledAreaFrom {q:s.carrier|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)):
    u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) z:=by
  by_contra miss
  let X:=fun i (q:s.carrier)=>(a i • coordinateToEuclidean (s.position q),d (j q))
  let T:=fun V:Set ℂ=>{q:s.carrier|j q∈d.source ∧ d (j q)∈V}
  have zero_of_empty(i:ℕ)(V:Set ℂ)(B:Set E3)(h:∀q:s.carrier,(X i q).1∈B → (X i q).2∉V):s.rescaledAreaFrom (T V) a i B=0:=by
    have eq:T V ∩ (fun q=>a i • coordinateToEuclidean (s.position q)) ⁻¹' B=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hit
      exact h q hit.2 hit.1.2
    rw [PaperSurface.rescaledAreaFrom,eq,measure_empty,mul_zero]
  have nonempty:Nonempty s.carrier:=by
    by_contra empty
    obtain ⟨i,positive⟩:=((ENNReal.tendsto_nhds_top_iff_nat.mp (mass univ univ_mem univ univ_mem)) 0).exists
    rw [zero_of_empty i univ univ (fun q=>False.elim (empty ⟨q⟩))] at positive
    simp at positive
  let _:=nonempty
  obtain ⟨r,rp,avoid⟩:=uniform_neighborhood_of_converging_seeds l fine X (fun _ _=>False) (isCompact_singleton (x:=(z,u))) (by
    intro p hp q cv
    obtain rfl:p=(z,u):=hp
    obtain ⟨vx,vu⟩:=(Prod.tendsto_iff _ _).mp cv
    exact False.elim (miss ⟨q,vx,vu⟩))
  have m:=mass (ball u r) (ball_mem_nhds _ rp) (ball z r) (ball_mem_nhds _ rp)
  obtain ⟨i,skip,positive⟩:=(avoid.and ((ENNReal.tendsto_nhds_top_iff_nat.mp m) 0)).exists
  have ex(q:s.carrier)(qx:(X i q).1∈ball z r)(qu:(X i q).2∈ball u r):False:=by
    apply skip _ rfl q
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨qx,qu⟩
  rw [zero_of_empty i (ball u r) (ball z r) ex] at positive
  simp at positive
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_joint_angular_area_concentration_gives_an_actual_material_limit
