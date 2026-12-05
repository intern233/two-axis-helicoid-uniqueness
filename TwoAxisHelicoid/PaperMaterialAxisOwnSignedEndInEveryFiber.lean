import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
import TwoAxisHelicoid.PaperOppositeSignedArcsForOriginalMaterialAxes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
/-- Rescaling the two actual rays supplies their distinct ideal endpoints
as material samples in every corresponding positive or negative axial fiber. -/
theorem true_signed_axis_supplies_material_labels_at_every_height
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r:ℝ}(m:E3)(Γ:ℝ→M)(coord:∀t,(Γ t:E3)=t • m)
    (u v:RoundEndIdealCircle r)(posEnd:Tendsto (d ∘ Γ) atTop (𝓝 (u:ℂ)))
    (negEnd:Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (v:ℂ)))
    {a:ℕ→ℝ}{l:Filter ℕ}(pos:∀i,0<a i)(shr:Tendsto a l (𝓝 0)):
    ∀t:ℝ,0<t→(u:ℂ)∈materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) (t • m) ∧
      (v:ℂ)∈materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) ((-t) • m):=by
  intro t tp
  let b:=fun i=>t/a i
  have grow:Tendsto b l atTop:=by
    apply Filter.tendsto_atTop.2;intro B
    let H:=max 1 B
    have hp:0<H:=zero_lt_one.trans_le (le_max_left _ _)
    filter_upwards [shr.eventually_lt_const (div_pos tp hp)] with i hi
    apply (le_max_right 1 B).trans
    apply (le_div_iff₀ (pos i)).2
    have h: a i*H<t:=(lt_div_iff₀ hp).mp hi
    simpa only [mul_comm] using h.le
  have exactPos(i:ℕ):a i • coordinateToEuclidean (s.position (j.symm (Γ (b i))))=t • m:=by
    rw [←jp,j.apply_symm_apply,coord,smul_smul]
    change (a i*(t/a i)) • m=t • m
    rw [show a i*(t/a i)=t by field_simp [(pos i).ne']]
  have exactNeg(i:ℕ):a i • coordinateToEuclidean (s.position (j.symm (Γ (-b i))))=(-t) • m:=by
    rw [←jp,j.apply_symm_apply,coord,smul_smul,mul_neg]
    change -(a i*(t/a i)) • m=(-t) • m
    rw [show a i*(t/a i)=t by field_simp [(pos i).ne']]
  refine ⟨⟨fun i=>j.symm (Γ (b i)),by simpa only [exactPos] using (tendsto_const_nhds (x:=t • m) (f:=l)),?_⟩,
    ⟨fun i=>j.symm (Γ (-b i)),by simpa only [exactNeg] using (tendsto_const_nhds (x:=(-t) • m) (f:=l)),?_⟩⟩
  · simpa only [Function.comp_def,j.apply_symm_apply] using posEnd.comp grow
  · simpa only [Function.comp_def,j.apply_symm_apply] using negEnd.comp grow
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_signed_axis_supplies_material_labels_at_every_height
