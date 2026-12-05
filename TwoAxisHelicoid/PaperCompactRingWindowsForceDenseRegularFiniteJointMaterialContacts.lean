import TwoAxisHelicoid.PaperActualTranslatedPolePropernessInEveryFiniteConjugateWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- When every conjugate-height window revisits a compact physical
annulus, the finite values jointly realized at regular spatial points of
the physical plane are dense on its whole conjugate line. -/
theorem compact_annular_windows_force_dense_joint_regular_plane_contacts
    {Z:ℂ→E3}{H:ℂ→ℂ}{m:E3}{c:ℝ}(height:∀z∈complexUnitDisk,(H z).re=inner ℝ (Z z) m)
    (returns:∀v:ℝ,∀d>0,∃ρ>0,∃R>ρ,∀η>0,∃z∈complexUnitDisk,|(H z).re-c|<η ∧ |(H z).im-v|<d ∧ dist (Z z) (c • m)∈Icc ρ R):
    ∀v:ℝ,∀d>0,∃v':ℝ,|v'-v|<d ∧∃q:E3,q≠c • m ∧ inner ℝ q m=c ∧
      (q,(⟨c,v'⟩:ℂ))∈closure ((fun z=>(Z z,H z)) '' complexUnitDisk):=by
  intro v d dp
  obtain ⟨ρ,ρp,R,_,hit⟩:=returns v (d/2) (half_pos dp)
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  choose z iz axial angle ann using fun i=>hit (e i) (ep i)
  let K:=closedBall (c • m) R ×ˢ Icc (v-d/2) (v+d/2)
  have comp:IsCompact K:=(isCompact_closedBall _ _).prod isCompact_Icc
  let seq:=fun i=>(Z (z i),(H (z i)).im)
  have member(i:ℕ):seq i∈K:=by
    refine ⟨mem_closedBall.mpr (ann i).2,?_⟩
    have st:=abs_lt.mp (angle i)
    constructor <;> linarith [st.1,st.2]
  obtain ⟨x,xmem,k,inc,conv⟩:=comp.tendsto_subseq member
  have X:Tendsto (fun i=>Z (z (k i))) atTop (𝓝 x.1):=continuous_fst.continuousAt.tendsto.comp conv
  have V:Tendsto (fun i=>(H (z (k i))).im) atTop (𝓝 x.2):=continuous_snd.continuousAt.tendsto.comp conv
  have near:Tendsto (fun i=>(H (z i)).re) atTop (𝓝 c):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>by simpa only [Real.dist_eq] using (axial i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have sel:=near.comp inc.tendsto_atTop
  have xn:ρ≤dist x.1 (c • m):=le_of_tendsto_of_tendsto' tendsto_const_nhds (X.dist tendsto_const_nhds) (fun i=>(ann (k i)).1)
  have xv:x.2∈Icc (v-d/2) (v+d/2):=xmem.2
  have yc:inner ℝ x.1 m=c:=tendsto_nhds_unique (X.inner tendsto_const_nhds) (sel.congr (fun i=>height _ (iz _)))
  have Hlim:Tendsto (fun i=>H (z (k i))) atTop (𝓝 (⟨c,x.2⟩:ℂ)):=by
    have h₁:=Complex.continuous_ofReal.continuousAt.tendsto.comp sel
    have h₂:=Complex.continuous_ofReal.continuousAt.tendsto.comp V
    have hh:=h₁.add (h₂.mul_const I)
    simpa only [Function.comp_apply,Complex.re_add_im,←Complex.mk_eq_add_mul_I] using hh
  refine ⟨x.2,abs_lt.mpr ⟨by linarith [xv.1],by linarith [xv.2]⟩,x.1,?_,yc,?_⟩
  · intro eq;rw [eq,dist_self] at xn;linarith
  · exact mem_closure_of_tendsto (X.prodMk_nhds Hlim) (.of_forall fun i=>mem_image_of_mem _ (iz (k i)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_annular_windows_force_dense_joint_regular_plane_contacts
