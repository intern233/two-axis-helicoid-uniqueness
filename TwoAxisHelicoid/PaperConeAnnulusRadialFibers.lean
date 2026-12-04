import TwoAxisHelicoid.PaperConeLogAnnulusCompact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology

/-- Every radial direction has only finitely many physical representatives
in a compact annular band of a positive cone on a centrally transverse
leaf. The radii of the band are arbitrary. -/
theorem cone_finite_radial_fibers_on_annuli
    (Λ:Set E3)(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ)(split:∀v,‖v‖≤‖P v‖+|T v|)
    (closed:∀v∈closure Λ,0<T v→v∈Λ){d:ℝ}(dp:0<d)
    (localInj:∀y∈Λ,T y=d*‖P y‖→∃W:Set E3,IsOpen W ∧ y∈W ∧ InjOn (fun v:E3=>(T v)⁻¹ • P v) (W∩Λ))
    {r:ℝ}(rp:0<r)(R:ℝ)(w:ℂ):
    {v:E3|v∈Λ ∧ T v=d*‖P v‖ ∧ r≤‖P v‖ ∧ ‖P v‖≤R ∧ P v=T v • w}.Finite:=by
  let K:={v:E3|v∈Λ ∧ T v=d*‖P v‖ ∧ r≤‖P v‖ ∧ ‖P v‖≤R}
  let B:={v:E3|v∈Λ ∧ T v=d*‖P v‖ ∧ r≤‖P v‖ ∧ ‖P v‖≤R ∧ P v=T v • w}
  have ck:IsCompact K:=(cone_leaf_compact_annulus_log_bound Λ P T split closed (fun _=>(0:ℂ)) continuousOn_const dp rp R).1
  have eq:B=K∩{v:E3|P v=T v • w}:=by ext v;simp only [B,K,mem_ofPred_eq,mem_inter_iff]; tauto
  have cb:IsCompact B:=eq ▸ ck.inter_right (isClosed_eq P.continuous (T.continuous.smul continuous_const))
  apply cb.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  obtain ⟨W,op,yo,inj⟩:=localInj y hy.1 hy.2.1
  have val(v:E3)(hv:v∈B):(T v)⁻¹ • P v=w:=by
    have h0:0<T v:=hv.2.1 ▸ mul_pos dp (rp.trans_le hv.2.2.1)
    rw [hv.2.2.2.2,inv_smul_smul₀ h0.ne']
  refine ⟨W,op,?_⟩
  ext v
  constructor
  · intro hv
    exact Set.mem_singleton_iff.mpr (inj ⟨hv.1,hv.2.1⟩ ⟨yo,hy.1⟩ ((val v hv.2).trans (val y hy).symm))
  · rintro ⟨⟩
    exact ⟨yo,hy⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cone_finite_radial_fibers_on_annuli
