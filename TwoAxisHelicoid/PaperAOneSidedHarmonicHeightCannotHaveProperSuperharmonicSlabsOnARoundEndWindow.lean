import TwoAxisHelicoid.PaperCKMRWeakComparison
import Mathlib.Analysis.Complex.ReImTopology

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff ComplexOrder

/-- In a finite-width conformal window an original harmonic coordinate
cannot stay nonnegative if each of its bounded positive-height slabs
has a superharmonic exhaustion at the ideal edge. The slab exhaustion
may have a compact exceptional core anywhere away from that edge. -/
theorem finite_width_end_window_excludes_a_one_sided_harmonic_height
    {a:ℝ}(ap:0<a)(h:ℂ→ℝ)
    (hh:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a → HarmonicAt h z)
    (pos:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a → 0≤h z)
    (slabs:∀H:ℝ,0<H → ∃F:ℂ→ℝ,
      (∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ → z.re<a → z.im∈Ioo (-a) a → h z<H → B≤F z) ∧
      ∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ → z.re<a → z.im∈Ioo (-a) a → h z<H → AnalyticAt ℝ F z ∧ (Δ F) z≤0):False:=by
  let C:Set ℂ:=Icc (0:ℝ) a ×ℂ Icc (-a) a
  let Q:Set ℂ:=Ioo (0:ℝ) a ×ℂ Ioo (-a) a
  have cC:IsCompact C:=isCompact_Icc.reProdIm isCompact_Icc
  have oQ:IsOpen Q:=isOpen_Ioo.reProdIm isOpen_Ioo
  have QC:Q⊆C:=fun _ hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  let z₀:ℂ:=(a/2:ℝ)
  have q₀:z₀∈Q:=⟨⟨half_pos ap,half_lt_self ap⟩,by change (-a)<0 ∧ 0<a;exact ⟨neg_lt_zero.mpr ap,ap⟩⟩
  let v:ℂ→ℝ:=fun z=>((z-(a:ℂ))^2).re
  have hv(z:ℂ):HarmonicAt v z:=((analyticAt_id.sub analyticAt_const).pow 2).harmonicAt_re
  have val(z:ℂ):v z=(z.re-a)^2-z.im^2:=by simp [v,pow_two,Complex.mul_re]
  have cap(z:ℂ)(hz:z∈C):v z≤a^2:=by
    rw [val];nlinarith [mul_nonneg hz.1.1 (show 0≤2*a-z.re by linarith [hz.1.2])]
  have edgeV(z:ℂ)(hz:z∈C)(zr:0<z.re)(out:z∉Q):v z≤0:=by
    rw [val]
    by_cases right:z.re=a
    · rw [right,sub_self];nlinarith [sq_nonneg z.im]
    have strict:z.re<a:=lt_of_le_of_ne hz.1.2 right
    have side:z.im= -a ∨ z.im=a:=by
      by_contra! no;exact out ⟨⟨zr,strict⟩,lt_of_le_of_ne hz.2.1 no.1.symm,lt_of_le_of_ne hz.2.2 no.2⟩
    rcases side with s|s <;> rw [s] <;> nlinarith [mul_nonneg hz.1.1 (show 0≤2*a-z.re by linarith [hz.1.2])]
  have h₀:=pos z₀ ⟨q₀.1.1,q₀.1.2.le⟩ (Ioo_subset_Icc_self q₀.2)
  let M:ℝ:=(h z₀+1)/(a/2)^2
  have mp:0<M:=div_pos (by linarith) (sq_pos_of_pos (half_pos ap))
  let H:=M*a^2
  have Hp:0<H:=mul_pos mp (sq_pos_of_pos ap)
  have Mv:M*v z₀=h z₀+1:=by
    have e:v z₀=(a/2)^2:=by rw [val];change (a/2-a)^2-(0:ℝ)^2=(a/2)^2;ring
    rw [e];exact div_mul_cancel₀ _ (sq_pos_of_pos (half_pos ap)).ne'
  have below:h z₀<H:=by have b:=mul_le_mul_of_nonneg_left (cap z₀ (QC q₀)) mp.le;rw [Mv] at b;exact lt_of_lt_of_le (lt_add_one _) b
  obtain ⟨F,grow,δ,dp,super⟩:=slabs H Hp
  obtain ⟨t,tp,nonnegative⟩:=grow 0
  let U:=Q ∩ h ⁻¹' Iio H
  have incl:U⊆C:=inter_subset_left.trans QC
  have op:IsOpen U:=isOpen_iff_mem_nhds.mpr (by
    intro z hz
    exact inter_mem (oQ.mem_nhds hz.1) ((hh z ⟨hz.1.1.1,hz.1.1.2.le⟩ (Ioo_subset_Icc_self hz.1.2)).1.continuousAt (Iio_mem_nhds hz.2)))
  let K:=C∩{z:ℂ|min δ t≤z.re}
  have ck:IsCompact K:=cC.inter_right (isClosed_le continuous_const continuous_re)
  let f:=fun z=>h z-M*v z
  have har(z:ℂ)(hc:z∈C)(zp:0<z.re):HarmonicAt f z:=(hh z ⟨zp,hc.1.2⟩ hc.2).sub (show HarmonicAt (M • v) z from (hv z).const_smul)
  have boundary(z:ℂ)(hc:z∈C)(zp:0<z.re)(notU:z∉U):0≤f z:=by
    by_cases iq:z∈Q
    · have le:H≤h z:=le_of_not_gt fun lt=>notU ⟨iq,lt⟩
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (cap z hc) mp.le).trans le)
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos mp.le (edgeV z hc zp iq)).trans (pos z ⟨zp,hc.1.2⟩ hc.2))
  have bound:=bounded_chart_weak_exhaustion_comparison (f:=f) (F:=F) op (cC.isBounded.subset incl) ck
    (fun z hz=>(har z hz.1 ((lt_min dp tp).trans_le hz.2)).1.continuousAt.continuousWithinAt)
    (fun z hz=>boundary z hz.1 ((lt_min dp tp).trans_le hz.2))
    (fun z hz=>⟨_root_.HarmonicAt.analyticAt (har z (incl hz) hz.1.1.1),(har z (incl hz) hz.1.1.1).2.self_of_nhds.le⟩)
    (show ∃B:ℝ,∀z∈U,B≤f z from ⟨-H,fun z hz=>by
      have p:=pos z ⟨hz.1.1.1,hz.1.1.2.le⟩ (Ioo_subset_Icc_self hz.1.2)
      have q:=mul_le_mul_of_nonneg_left (cap z (incl hz)) mp.le
      dsimp [f,H] at *;linarith⟩) (by
      intro z hz notK
      have lt:z.re<min δ t:=lt_of_not_ge fun ge=>notK ⟨incl hz,ge⟩
      exact ⟨nonnegative z ⟨hz.1.1.1,lt.trans_le (min_le_right ..)⟩ hz.1.1.2 hz.1.2 hz.2,
        super z ⟨hz.1.1.1,lt.trans_le (min_le_left ..)⟩ hz.1.1.2 hz.1.2 hz.2⟩) (by
      intro z front
      have Cmem:=closure_minimal incl cC.isClosed front.1
      have notU:z∉U:=fun hu=>front.2 (op.interior_eq.symm ▸ hu)
      rcases Cmem.1.1.eq_or_lt with at0|zr
      · right
        apply Filter.tendsto_atTop.mpr
        intro B
        obtain ⟨e,ep,control⟩:=grow B
        have close:∀ᶠ w in 𝓝[U] z,w.re<e:=mem_nhdsWithin_of_mem_nhds (continuous_re.continuousAt (Iio_mem_nhds (at0 ▸ ep)))
        filter_upwards [self_mem_nhdsWithin,close] with w hw near
        exact control w ⟨hw.1.1.1,near⟩ hw.1.1.2 hw.1.2 hw.2
      · left
        intro e ep
        have lim:=(har z Cmem zr).1.continuousAt.continuousWithinAt (s:=U)
        have near:∀ᶠ w in 𝓝[U] z, -e<f w:=lim (Ioi_mem_nhds (lt_of_lt_of_le (neg_lt_zero.mpr ep) (boundary z Cmem zr notU)))
        exact near.mono fun _ h=>h.le)
  have test:=bound z₀ ⟨q₀,below⟩
  change 0≤h z₀-M*v z₀ at test
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_width_end_window_excludes_a_one_sided_harmonic_height
