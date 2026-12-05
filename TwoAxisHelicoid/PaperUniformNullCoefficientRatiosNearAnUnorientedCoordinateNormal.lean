import TwoAxisHelicoid.PaperActualChartWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology

private theorem null_vector_zero_of_two_vanishing_coordinates (c:Fin 3→ℂ) (null:∑i,c i^2=0)
    {k j:Fin 3} (different:k≠j) (pk:c k=0) (pj:c j=0) : c=0 := by
  funext i
  fin_cases k <;> fin_cases j <;> fin_cases i <;> simp_all [Fin.sum_univ_three]

/-- Close to either orientation of a fixed coordinate normal, the
normal coordinate of a nonzero complex null tangent vector is small
relative to every fixed transverse complex coordinate. -/
theorem null_coordinate_small_relative_to_transverse_near_unsigned_pole
    {k j:Fin 3} (diff:k≠j) {ε:ℝ} (ep:0<ε) :
    let m:E3:=EuclideanSpace.single k 1
    ∃ δ>0,∀ (n:E3) (c:Fin 3→ℂ), (‖n-m‖<δ ∨ ‖n+m‖<δ) → c≠0 →
      (∑i,c i^2)=0 → (∑i,(n i:ℂ)*c i)=0 → ‖c k‖<ε*‖c j‖ := by
  intro m
  let F:=Fin 3→ℂ
  let K:=sphere (0:F) 1
  let _ : CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let bad:Set (E3 × K):={p| (∑i,(p.2.val i)^2)=0 ∧ (∑i,(p.1 i:ℂ)*p.2.val i)=0 ∧ ε*‖p.2.val j‖≤‖p.2.val k‖}
  have coord (i:Fin 3):Continuous (fun p:E3 × K=>p.2.val i):=(continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have realC (i:Fin 3):Continuous (fun p:E3 × K=>(p.1 i:ℂ)):=Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) i).continuous.comp continuous_fst)
  have closed:IsClosed bad:=by
    apply IsClosed.inter (isClosed_eq (continuous_finsetSum _ (fun i _=>(coord i).pow 2)) continuous_const)
    exact (isClosed_eq (continuous_finsetSum _ (fun i _=>(realC i).mul (coord i))) continuous_const).inter
      (isClosed_le (continuous_const.mul (coord j).norm) (coord k).norm)
  have off:m∉Prod.fst '' bad:=by
    rintro ⟨⟨n,c⟩,⟨null,orth,le⟩,eq⟩
    change n=m at eq
    subst n
    have orth' : (∑i:Fin 3,(((EuclideanSpace.single k (1:ℝ):E3) i):ℂ)*c.val i)=0 := orth
    have pk:c.val k=0:=by fin_cases k <;> simpa [Fin.sum_univ_three] using orth'
    change ε*‖c.val j‖≤‖c.val k‖ at le
    rw [pk,norm_zero] at le
    have pj:c.val j=0:=by
      by_contra ne
      exact (mul_pos ep (norm_pos_iff.mpr ne)).not_ge le
    have all:=null_vector_zero_of_two_vanishing_coordinates c.val null diff pk pj
    have cn:‖c.val‖=1:=mem_sphere_zero_iff_norm.mp c.property
    simp only [all,norm_zero,zero_ne_one] at cn
  have cc:IsClosed (Prod.fst '' bad):=isClosedMap_fst_of_compactSpace _ closed
  obtain ⟨δ,dp,near⟩:=Metric.mem_nhds_iff.mp (cc.isOpen_compl.mem_nhds off)
  refine ⟨δ,dp,?_⟩
  have pos (n:E3) (c:F) (close:‖n-m‖<δ) (nz:c≠0) (null:(∑i,c i^2)=0) (orth:(∑i,(n i:ℂ)*c i)=0):
      ‖c k‖<ε*‖c j‖:=by
    by_contra! neg
    let b:ℂ:=(‖c‖:ℂ)⁻¹
    have normB:‖b‖=‖c‖⁻¹:=by simp [b]
    let C:K:=⟨b • c,by rw [mem_sphere_zero_iff_norm,norm_smul,normB,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]⟩
    apply near (show n∈ball m δ by simpa only [mem_ball,dist_eq_norm] using close)
    refine ⟨(n,C),⟨?_,?_,?_⟩,rfl⟩
    · change (∑i,(b*c i)^2)=0
      simp only [mul_pow,←Finset.mul_sum,null,mul_zero]
    · change (∑i,(n i:ℂ)*(b*c i))=0
      simp only [mul_left_comm (n _:ℂ) b,←Finset.mul_sum,orth,mul_zero]
    · change ε*‖b*c j‖≤‖b*c k‖
      rw [norm_mul,norm_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left neg (norm_nonneg _)
  intro n c close nz null orth
  rcases close with plus|minus
  · exact pos n c plus nz null orth
  · have closeMinus : ‖-n-m‖<δ := by rw [show -n-m= -(n+m) by abel,norm_neg];exact minus
    apply pos (-n) c closeMinus nz null
    have eq (i:Fin 3) : (-n) i = -(n i) := rfl
    simp only [eq,Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib,orth,neg_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_coordinate_small_relative_to_transverse_near_unsigned_pole
