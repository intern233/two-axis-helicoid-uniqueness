import TwoAxisHelicoid.PaperEveryActualShortPhysicalPathControlsItsTrueEndConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped RealInnerProductSpace
private theorem bracket {h:ℕ→ℝ}{N:ℕ}{y:ℝ}(len:0< N)(start:h 0≤ y)(last:y≤ h N):∃i< N,h i≤ y ∧ y≤ h (i+1):=by
  induction N with
  | zero=>omega
  | succ N ih=>
    by_cases done:h N≤ y
    · exact ⟨N,Nat.lt_succ_self _,done,last⟩
    · have pos:0< N:=by
        by_contra! nh
        have e:N=0:=by omega
        exact done (e ▸ start)
      obtain ⟨j,b,a,c⟩:=ih pos (le_of_not_ge done)
      exact ⟨j,b.trans (Nat.lt_succ_self N),a,c⟩

/-- The chain can have unboundedly many curvature scales. Consecutive physical heights both separate and connect their capture windows. The alternative cone bound brings every extra core in the same height range into one of those windows. -/
theorem a_single_ordered_chain_of_actual_curvature_cores_with_overlapping_capture_radii_bounds_the_companion_diameter_independently_of_the_number_of_centers {S:Type*}(X Q:S→E3)(h s:S→ℝ)
    {B D M:ℝ}(b1:1≤ B)(dp:0≤ D)(sp:∀u,0≤ s u)(size:∀u,s u≤ M)
    (cone:∀u v:S,dist (X u) (X v)≤ B*max (s u) (s v) ∨ dist (X u) (X v)≤ B*|h u-h v|)
    (capture:∀u v:S,dist (X u) (X v)≤ B^2*max (s u) (s v) → dist (Q u) (Q v)≤ D*max (s u) (s v))
    (c:ℕ→S)(N:ℕ)(len:0< N)
    (edges:∀i< N,let Δ:=h (c (i+1))-h (c i);let r:=max (s (c i)) (s (c (i+1)));r≤ B*Δ ∧ Δ≤ B*r)
    (u v:S)(hu:h u∈Icc (h (c 0)) (h (c N)))(hv:h v∈Icc (h (c 0)) (h (c N))):
    dist (Q u) (Q v)≤2*D*(M+B*(h (c N)-h (c 0))):=by
  have bp:0< B:=zero_lt_one.trans_le b1
  have localStep (p q:S)(near:|h p-h q|≤ B*max (s p) (s q)):dist (Q p) (Q q)≤ D*max (s p) (s q):=by
    apply capture
    rcases cone p q with close|narrow
    · have pos:0≤ max (s p) (s q):=(sp p).trans (le_max_left _ _)
      exact close.trans (by nlinarith only [mul_nonneg (mul_nonneg bp.le (sub_nonneg.mpr b1)) pos])
    · exact narrow.trans ((mul_le_mul_of_nonneg_left near bp.le).trans_eq (by ring))
  have order(i:ℕ)(ix:i< N):h (c i)≤ h (c (i+1)):=by
    have g:0≤ max (s (c i)) (s (c (i+1))):=(sp _).trans (le_max_left _ _)
    have w:0≤ B*(h (c (i+1))-h (c i)):=g.trans (edges i ix).1
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left bp).mp w)
  have total(j:ℕ)(le:j≤ N): dist (Q (c 0)) (Q (c j))≤ D*B*(h (c j)-h (c 0)):=by
    induction j with
    | zero=>simp
    | succ j ih=>
      have ix:j< N:=by omega
      have step:=localStep (c j) (c (j+1)) (by rw [abs_of_nonpos (sub_nonpos.mpr (order j ix))];linarith only [(edges j ix).2])
      have val:=step.trans (mul_le_mul_of_nonneg_left (edges j ix).1 dp)
      linarith only [dist_triangle (Q (c 0)) (Q (c j)) (Q (c (j+1))),ih ix.le,val]
  have endBound(j:ℕ)(le:j≤ N):h (c j)≤ h (c N):=by
    have monotone(k:ℕ)(jk:j≤ k)(kn:k≤ N):h (c j)≤ h (c k):=by
      induction k,jk using Nat.le_induction with
      | base=>rfl
      | succ k _ ih=>exact (ih (by omega)).trans (order k (by omega))
    exact monotone N le le_rfl
  have connection(p:S)(hp:h p∈Icc (h (c 0)) (h (c N))):dist (Q p) (Q (c 0))≤ D*(M+B*(h (c N)-h (c 0))):=by
    obtain ⟨j,ix,lo,hi⟩:=bracket (h:=fun i=>h (c i)) len hp.1 hp.2
    have choose:∃k≤ N,|h p-h (c k)|≤ B*max (s p) (s (c k)):=by
      by_cases large:s (c j)≤ s (c (j+1))
      · refine ⟨j+1,ix,?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hi)]
        have e:=(edges j ix).2
        rw [max_eq_right large] at e
        linarith only [lo,e,mul_le_mul_of_nonneg_left (le_max_right (s p) (s (c (j+1)))) bp.le]
      · refine ⟨j,ix.le,?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr lo)]
        have e:=(edges j ix).2
        rw [max_eq_left (le_of_not_ge large)] at e
        linarith only [hi,e,mul_le_mul_of_nonneg_left (le_max_right (s p) (s (c j))) bp.le]
    obtain ⟨k,kn,link⟩:=choose
    have qbound:=(localStep p (c k) link).trans (mul_le_mul_of_nonneg_left (max_le (size p) (size _)) dp)
    have main:=total k kn
    rw [dist_comm] at main
    nlinarith only [dist_triangle (Q p) (Q (c k)) (Q (c 0)),qbound,main,mul_le_mul_of_nonneg_left (endBound k kn) (mul_nonneg dp bp.le)]
  have a:=connection u hu
  have b:=connection v hv
  rw [dist_comm] at b
  linarith only [a,b,dist_triangle (Q u) (Q (c 0)) (Q v)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_ordered_chain_of_actual_curvature_cores_with_overlapping_capture_radii_bounds_the_companion_diameter_independently_of_the_number_of_centers
