import TwoAxisHelicoid.PaperRadialGrowthRecordsGiveOneMarkedSphereAndVanishingMarksAtTheOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric

/-- Local boundedness suffices to select radial near-maximizers up
to additive error one in their height-to-radius quotient. The quotient
diverges and therefore the relative error tends to zero. -/
private theorem sharp_radial_records {Q:Type*}(r f:Q→ℝ)(nonneg:∀p,0≤r p)
    (bounded:∀C:ℝ,∃B:ℝ,∀p,r p≤C → |f p|≤B)
    (unbounded:¬∃C:ℝ,∀p,|f p|≤C*(1+r p)):
    ∃q:ℕ→Q,∀i:ℕ,(i:ℝ)+1<r (q i) ∧ (i:ℝ)+1< |f (q i)|/(1+r (q i)) ∧
      ∀p,r p≤r (q i) → |f p|/(1+r p)≤(1+1/((i:ℝ)+1))*(|f (q i)|/(1+r (q i))):=by
  classical
  let g(p:Q):=|f p|/(1+r p)
  have pos(p:Q):0<1+r p:=by linarith only [nonneg p]
  have ub(C:ℝ):∃p:Q,C<g p:=by
    by_contra! h
    apply unbounded ⟨C,fun p=>(div_le_iff₀ (pos p)).mp (h p)⟩
  have step(i:ℕ):∃q:Q,(i:ℝ)+1<r q ∧ (i:ℝ)+1<g q ∧ ∀p,r p≤r q → g p≤(1+1/((i:ℝ)+1))*g q:=by
    obtain ⟨B,localCap⟩:=bounded ((i:ℝ)+1)
    let k:=max ((i:ℝ)+1) B
    obtain ⟨p,large⟩:=ub (k+2)
    let G:Set ℝ:=g '' {z:Q|r z≤r p}
    have member:g p∈G:=⟨p,show r p≤r p from le_rfl,rfl⟩
    have gb(q:Q):g q≤|f q|:=div_le_self (abs_nonneg _) (by linarith only [nonneg q])
    obtain ⟨D,hD⟩:=bounded (r p)
    have bd:BddAbove G:=⟨D,by rintro _ ⟨w,hw,rfl⟩;exact (gb w).trans (hD w hw)⟩
    obtain ⟨b,bb,near⟩:=exists_lt_of_lt_csSup ⟨g p,member⟩ (show sSup G-1<sSup G by linarith)
    obtain ⟨q,qr,rfl⟩:=bb
    have high:k<g q:=by linarith [le_csSup bd member]
    have iq:(i:ℝ)+1<g q:=(le_max_left _ _).trans_lt high
    have esc:(i:ℝ)+1<r q:=by
      by_contra! h
      exact (lt_of_le_of_lt (le_max_right _ _) high).not_ge ((gb q).trans (localCap q h))
    refine ⟨q,esc,iq,?_⟩
    intro w wr
    have est:=le_csSup bd (show g w∈G from ⟨w,wr.trans qr,rfl⟩)
    have gt:1≤g q/((i:ℝ)+1):=(one_le_div (by positivity)).mpr iq.le
    rw [add_mul,one_mul,one_div,←div_eq_inv_mul]
    linarith
  choose q h using step
  exact ⟨q,h⟩

/-- With shrinking position scale and faster shrinking scalar scale,
the signed unit radial record has asymptotic inner envelope of slope one. -/
theorem superlinear_original_growth_has_a_unit_record_whose_inner_radial_mark_envelope_converges_to_slope_one
    {Q:Type*}(X:Q→E3)(F:Q→ℝ)
    (bounded:∀C:ℝ,∃B:ℝ,∀p,‖X p‖≤C → |F p|≤B)
    (unbounded:¬∃C:ℝ,∀p,|F p|≤C*(1+‖X p‖)):
    ∃(q:ℕ→Q)(a b e:ℕ→ℝ),(∀i,0<a i) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 1) ∧
      (∀i,‖a i • X (q i)‖=1) ∧ (∀i,b i*(a i*F (q i))=1) ∧
      ∀i p,‖a i • X p‖≤1 → |b i*(a i*F p)|≤e i*(a i+‖a i • X p‖):=by
  obtain ⟨q,rec⟩:=sharp_radial_records (fun p=>‖X p‖) F (fun _=>norm_nonneg _) bounded unbounded
  let r:=fun i=>‖X (q i)‖
  let a:=fun i=>(r i)⁻¹
  let b:=fun i=>r i/F (q i)
  have rp(i:ℕ):0<r i:=lt_trans (by positivity) (rec i).1
  have pos(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have g(i:ℕ):((i:ℝ)+1)*(1+r i)< |F (q i)|:=(lt_div_iff₀ (by linarith only [rp i])).mp (rec i).2.1
  have fp(i:ℕ):0 < |F (q i)|:=lt_trans (mul_pos (by positivity) (by linarith only [rp i])) (g i)
  have nz(i:ℕ):F (q i)≠0:=abs_pos.mp (fp i)
  have grow:Tendsto r atTop atTop:=tendsto_atTop_mono (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (rec i).1.le) tendsto_natCast_atTop_atTop
  have ba:Tendsto b atTop (𝓝 0):=by
    apply squeeze_zero_norm (fun i=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs,show b i=r i/F (q i) from rfl,abs_div,abs_of_pos (rp i),div_le_div_iff₀ (fp i) (by positivity)]
    nlinarith only [g i,Nat.cast_nonneg (α:=ℝ) i]
  let e:=fun i:ℕ=>1+1/((i:ℝ)+1)
  have ec:Tendsto e atTop (𝓝 1):=by simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ))
  refine ⟨q,a,b,e,pos,tendsto_inv_atTop_zero.comp grow,ba,ec,fun i=>?_,fun i=>?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (pos i).le];exact inv_mul_cancel₀ (rp i).ne'
  · dsimp only [a,b];field_simp [(rp i).ne',nz i]
  intro i p inside
  have mag:‖a i • X p‖=‖X p‖/r i:=by rw [norm_smul,Real.norm_of_nonneg (pos i).le,div_eq_inv_mul]
  have range:‖X p‖≤r i:=by rw [mag,div_le_one (rp i)] at inside;exact inside
  have est:= (rec i).2.2 p range
  have left:|b i*(a i*F p)|=|F p|/|F (q i)|:=by
    rw [show b i*(a i*F p)=F p/F (q i) from by dsimp only [b,a];field_simp [(rp i).ne',nz i],abs_div]
  rw [left,mag]
  have hi:|F p| *(1+r i)≤e i* |F (q i)| *(1+‖X p‖):=by
    calc _≤(e i*(|F (q i)|/(1+r i))*(1+‖X p‖))*(1+r i):=
           mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp est) (by linarith only [rp i])
         _=e i* |F (q i)| *(1+‖X p‖):=by field_simp [show 1+r i≠0 from (by linarith only [rp i])]
  have rat:|F p|/|F (q i)|≤e i*((1+‖X p‖)/r i):=by
    rw [div_le_iff₀ (fp i)]
    calc |F p|≤(e i* |F (q i)| *(1+‖X p‖))/r i:=by
           apply (le_div_iff₀ (rp i)).mpr
           nlinarith only [hi,abs_nonneg (F p)]
         _=e i*((1+‖X p‖)/r i)* |F (q i)|:=by ring
  simpa only [a,add_div,one_div] using rat
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.superlinear_original_growth_has_a_unit_record_whose_inner_radial_mark_envelope_converges_to_slope_one
