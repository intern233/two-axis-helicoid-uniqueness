import TwoAxisHelicoid.PaperNormalizedAreaConcentration
import TwoAxisHelicoid.PaperSparsePhysicalAreaConformalEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
theorem raw_rescaled_shell_area_infinite_of_no_conformal_fill
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} (pos:∀j,0<a j) {l:Filter ℕ} (shrinks:Tendsto a l (𝓝 0))
    {t u:ℝ} (tp:0<t) (up:1<u):
    Tendsto (fun j=>s.rescaledPhysicalArea a j {x|t≤‖x‖ ∧ ‖x‖≤u*t}) l (𝓝 ⊤):=by
  let X:=coordinateToEuclidean ∘ s.position
  let μ:=s.physicalRiemannianArea
  let R:=fun j=>t/a j
  let K:Set E3:={x|t≤‖x‖ ∧ ‖x‖≤u*t}
  have esc:Tendsto R l atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro v
    let k:=max v 1
    have kp:0<k:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [shrinks.eventually_lt_const (div_pos tp kp)] with j hj
    exact (le_max_left _ _).trans ((le_div_iff₀ (pos j)).mpr (by nlinarith only [(lt_div_iff₀ kp).mp hj]))
  apply ENNReal.tendsto_nhds_top
  intro n
  let C:=((n:ℝ)+1)/t^2
  have h:=raw_every_shell_area_diverges_of_no_conformal_fill s hs normal hS no u up C
  filter_upwards [esc.eventually h] with j big
  have aj:=pos j
  have sh:{p:s.carrier|R j≤‖X p‖ ∧ ‖X p‖≤u*R j}=(fun p=>a j • X p) ⁻¹' K:=by
    ext p
    change ((t/a j)≤‖X p‖ ∧ ‖X p‖≤u*(t/a j)) ↔ (t≤‖a j • X p‖ ∧ ‖a j • X p‖≤u*t)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos aj,←mul_div_assoc,div_le_iff₀ aj,le_div_iff₀ aj,mul_comm (a j)]
  change ENNReal.ofReal (C*(R j)^2) < μ {p|R j≤‖X p‖ ∧ ‖X p‖≤u*R j} at big
  rw [sh] at big
  have id:(a j)^2*(C*(R j)^2)=(n:ℝ)+1:=by dsimp [C,R];field_simp
  have eq:(ENNReal.ofReal (a j))^2*ENNReal.ofReal (C*(R j)^2)=(n:ℝ≥0∞)+1:=by
    rw [←ENNReal.ofReal_pow aj.le,←ENNReal.ofReal_mul (sq_nonneg _),id,ENNReal.ofReal_add (by positivity) (by norm_num)]
    simp
  change (n:ℝ≥0∞)<(ENNReal.ofReal (a j))^2*μ ((fun p=>a j • X p) ⁻¹' K)
  calc
    _ < (n:ℝ≥0∞)+1:=by exact_mod_cast Nat.lt_succ_self n
    _ = _:=eq.symm
    _ ≤ _:=mul_le_mul_of_nonneg_left big.le bot_le

theorem raw_area_concentration_on_every_sphere_of_no_conformal_fill
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} (pos:∀j,0<a j) (l:Ultrafilter ℕ) (shrinks:Tendsto a (l:Filter ℕ) (𝓝 0)):
    ∀r:ℝ,0<r→∃x:E3,‖x‖=r ∧ x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
  let K:=areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)
  have cl:IsClosed K:=areaConcentrationSet_closed _ _
  have closed:IsClosed ((fun x:E3=>‖x‖) '' K):=by
    simpa only [dist_zero_left] using isClosedMap_dist (0:E3) K cl
  intro r rp
  have close:r∈closure ((fun x:E3=>‖x‖) '' K):=by
    apply Metric.mem_closure_iff.mpr
    intro e ep
    let u:=1+(e/2)/r
    have up:1<u:=by dsimp [u];linarith [div_pos (half_pos ep) rp]
    let A:Set E3:={x|r≤‖x‖ ∧ ‖x‖≤u*r}
    have ca:IsCompact A:=(isCompact_closedBall (0:E3) (u*r)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun x hx=>mem_closedBall_zero_iff.mpr hx.2)
    obtain ⟨x,hx,conc⟩:=s.compact_large_area_has_concentration_point a l ca
      (raw_rescaled_shell_area_infinite_of_no_conformal_fill s hs normal hS no pos shrinks rp up)
    refine ⟨‖x‖,⟨x,conc,rfl⟩,?_⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1)]
    have eq:u*r=r+e/2:=by dsimp [u];field_simp
    have ub:=eq ▸ hx.2
    linarith
  obtain ⟨x,hx,e⟩:=closed.closure_eq ▸ close
  exact ⟨x,e,hx⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_area_concentration_on_every_sphere_of_no_conformal_fill
