import TwoAxisHelicoid.PaperEveryWholeExteriorLogarithmicSingleLeafSheetHasAUniformStrictTurnOrderOrIsExactlyPeriodic
import TwoAxisHelicoid.PaperCompactFamilyLowLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric Topology
open scoped Topology unitInterval

/-- A complete family of small-height sections across a projected disk
contracts an entire turn based at a sufficiently low seed. -/
theorem uniform_low_sections_across_a_closed_projected_disk_force_a_closed_turn_from_each_sufficiently_low_seed
    {M:Type*}[TopologicalSpace M][T2Space M](P:M→ℂ)(h:M→ℝ)
    (positive:∀q,0<h q){U:Set M}(op:IsOpen U)(loc:IsLocalHomeomorphOn P U)
    {R ρ δ:ℝ}(rp:0<ρ)(dp:0<δ)
    (reg:∀q,‖P q‖≤R → h q<δ → q∈U)
    (charts:∀q,‖P q‖≤R → h q<δ → ∃f:C(ball (P q) ρ,M),
      (∀b:ball (P q) ρ,(b:ℂ)=P q → f b=q) ∧ ∀b,P (f b)=b ∧ h (f b)≤8*h q):
    ∃ε>0,∀q:M,‖P q‖≤R → h q<ε → ∃γ:C(unitInterval,M),γ 0=q ∧ γ 1=q ∧
      ∀t:unitInterval,γ t∈U ∧ P (γ t)=Complex.exp (((t:ℝ):ℂ)*(2*(Real.pi:ℂ)*Complex.I))*P q := by
  let T:=closedBall (0:ℂ) R
  let _:CompactSpace T:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let τ:ℂ:=2*(Real.pi:ℂ)*Complex.I
  have tre:τ.re=0:=by dsimp [τ];rw [Complex.mul_I_re];norm_num
  let spin(t:unitInterval):=Complex.exp (((t:ℝ):ℂ)*τ)
  have sc:Continuous spin:=by dsimp [spin];fun_prop
  have sn(t:unitInterval):‖spin t‖=1:=by simp [spin,Complex.norm_exp,Complex.mul_re,tre]
  have s0:spin 0=1:=by simp [spin]
  have s1:spin 1=1:=by simp [spin,τ]
  let B:C(unitInterval×(unitInterval×T),ℂ):=⟨fun z:unitInterval×(unitInterval×T)=>
    (1-(z.1:ℝ)) • (z.2.2.val:ℂ)+(z.1:ℝ) • (spin z.2.1*z.2.2.val),by dsimp [spin];fun_prop⟩
  have normB(t:unitInterval)(k:unitInterval×T):‖B (t,k)‖≤R:=by
    change ‖(1-(t:ℝ)) • (k.2.val:ℂ)+(t:ℝ) • (spin k.1*k.2.val)‖≤R
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,norm_mul,sn,one_mul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),Real.norm_of_nonneg t.2.1]
    have big:‖k.2.val‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using (show k.2.val∈closedBall 0 R from k.2.property)
    linarith only [big,show (1-(t:ℝ))*‖k.2.val‖+(t:ℝ)*‖k.2.val‖=‖k.2.val‖ by ring]
  obtain ⟨C,c1,lifts⟩:=compact_family_uniform_low_lift_bound (M:=M) B.curry rp
  have cp:0<C:=zero_lt_one.trans_le c1
  refine ⟨δ/C,div_pos dp cp,?_⟩
  intro q qR qlow
  let b:T:=⟨P q,by change P q∈closedBall 0 R;simpa only [mem_closedBall,dist_zero_right] using qR⟩
  let β:C(unitInterval×unitInterval,ℂ):=⟨fun z=>B (z.1,z.2,b),
    B.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
  have initial(t:unitInterval):β (0,t)=P q:=by simp [β,B,b]
  have endpoint(t:unitInterval):β (1,t)=spin t*P q:=by simp [β,B,b]
  have ends(t j:unitInterval)(ej:spin j=1):β (t,j)=P q:=by
    change (1-(t:ℝ)) • P q+(t:ℝ) • (spin j*P q)=P q
    rw [ej,one_mul,←add_smul,sub_add_cancel,one_smul]
  obtain ⟨F,base,into⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family P op loc β
    (fun _=>q) continuous_const (fun _ _ _=>True) (by
      intro j
      obtain ⟨g,g0,go⟩:=lifts (j,b) univ P h δ (fun v _=>positive v) (fun t v _ eq small=>by
        obtain ⟨f,start,cov⟩:=charts v (eq ▸ normB t (j,b)) small
        exact ⟨f,f.continuous,start,fun w=>⟨mem_univ _,cov w⟩⟩) q (mem_univ _) (initial j).symm
        (by linarith only [(lt_div_iff₀ cp).mp qlow])
      refine ⟨g,g0,?_⟩
      intro t
      have proj:P (g t)=β (t,j):=(go t).2.1
      have tiny:=((go t).2.2).trans_lt (show C*h q<δ by linarith only [(lt_div_iff₀ cp).mp qlow])
      exact ⟨reg _ (proj ▸ normB t (j,b)) tiny,proj,trivial⟩)
  have constant(j:unitInterval)(ej:spin j=1):F (1,j)=q:=by
    let g:C(unitInterval,M):=⟨fun t=>F (t,j),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have eq(t:unitInterval):P (g t)=P (g 0):=((into t j).2.1.trans (ends t j ej)).trans (((into 0 j).2.1.trans (ends 0 j ej)).symm)
    exact (a_continuous_constant_projection_path_stays_at_its_own_starting_point loc g (fun t=>(into t _).1) eq 1).trans (base _)
  refine ⟨⟨fun t=>F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,constant 0 s0,constant 1 s1,?_⟩
  intro t
  exact ⟨(into 1 t).1,(into 1 t).2.1.trans (endpoint t)⟩

/-- An outward logarithmic sheet with arbitrarily small height over a bounded
projected disk must close a full turn when the entire projected disk admits
uniform small-height lifting charts. -/
theorem a_whole_outward_logarithmic_sheet_approaching_the_face_of_a_uniformly_regular_projected_disk_has_a_closing_turn
    {M:Type*}[TopologicalSpace M][T2Space M](P:M→ℂ)(h:M→ℝ)
    (positive:∀q,0<h q){U:Set M}(op:IsOpen U)(loc:IsLocalHomeomorphOn P U)
    {R ρ δ:ℝ}(rp:0<ρ)(dp:0<δ)
    (reg:∀q,‖P q‖≤R → h q<δ → q∈U)
    (charts:∀q,‖P q‖≤R → h q<δ → ∃f:C(ball (P q) ρ,M),
      (∀b:ball (P q) ρ,(b:ℂ)=P q → f b=q) ∧ ∀b,P (f b)=b ∧ h (f b)≤8*h q)
    (G:C({z:ℂ|0≤z.re},M)){b:ℂ}(proj:∀z,P (G z)=Complex.exp z.val*b)
    (near:∀ε>0,∃z,‖P (G z)‖≤R ∧ h (G z)<ε):
    ∃z,G (exteriorLogarithmicPositiveTurn z)=G z := by
  obtain ⟨ε,ep,lift⟩:=uniform_low_sections_across_a_closed_projected_disk_force_a_closed_turn_from_each_sufficiently_low_seed P h positive op loc rp dp reg charts
  obtain ⟨z,bound,close⟩:=near ε ep
  obtain ⟨g,g0,g1,go⟩:=lift (G z) bound close
  let τ:ℂ:=2*(Real.pi:ℂ)*Complex.I
  have tre:τ.re=0:=by dsimp [τ];rw [Complex.mul_I_re];norm_num
  let β(t:unitInterval):{z:ℂ|0≤z.re}:=⟨z.val+((t:ℝ):ℂ)*τ,by
    change 0≤(z.val+((t:ℝ):ℂ)*τ).re
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_im,zero_mul,tre,mul_zero,sub_zero,add_zero] using (show 0≤z.val.re from z.2)⟩
  have bc:Continuous β:=by apply Continuous.subtype_mk;fun_prop
  let f:C(unitInterval,M):=⟨G ∘ β,G.continuous.comp bc⟩
  have b0:β 0=z:=Subtype.ext (by simp [β])
  have b1:β 1=exteriorLogarithmicPositiveTurn z:=Subtype.ext (by simp [β,exteriorLogarithmicPositiveTurn,τ])
  have equal(t:unitInterval):P (g t)=P (f t):=by
    change P (g t)=P (G (β t))
    rw [(go t).2,proj,proj];change _=Complex.exp (z.val+((t:ℝ):ℂ)*τ)*b
    rw [Complex.exp_add];ring
  have start:g 0=f 0:=by change g 0=G (β 0);rw [g0,b0]
  have endeq:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space P loc g f (fun t=>(go t).1) equal 0 start 1
  refine ⟨z,?_⟩
  rw [←b1,←g1];exact endeq.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_low_sections_across_a_closed_projected_disk_force_a_closed_turn_from_each_sufficiently_low_seed
#print axioms TwoAxisHelicoid.Paper.a_whole_outward_logarithmic_sheet_approaching_the_face_of_a_uniformly_regular_projected_disk_has_a_closing_turn
