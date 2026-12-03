import TwoAxisHelicoid.PaperMeromorphicPrimitiveOrder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric
open scoped Topology ComplexConjugate

private theorem dominant_horizontal_primitive {A B : ℂ → ℂ} {t : ℤ} (pos : 0<t)
    (da : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ A z)
    (db : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ B z)
    (ma : MeromorphicAt (deriv A) 0) (mb : MeromorphicAt (deriv B) 0)
    (oa : meromorphicOrderAt (deriv A) 0=((-t-2:ℤ):WithTop ℤ))
    (ob : meromorphicOrderAt (deriv B) 0=((t-2:ℤ):WithTop ℤ)) :
    MeromorphicAt A 0 ∧ meromorphicOrderAt A 0=((-(t+1):ℤ):WithTop ℤ) ∧
      ∃ Q : ℂ→ℂ, AnalyticAt ℂ Q 0 ∧ B =ᶠ[𝓝[≠] (0:ℂ)] Q := by
  obtain ⟨a,_,o⟩ := meromorphic_primitive_order_of_negative_derivative da ma oa (by omega)
  have t1 : t≠1 := by
    intro t1
    apply meromorphic_derivative_ne_simple_pole db mb
    simpa [t1] using ob
  have n : (0:ℤ)≤t-2 := by omega
  refine ⟨a,?_,analytic_representative_of_regular_derivative db mb (by rw [ob]; exact_mod_cast n)⟩
  rwa [show -(t+1) = -t-2+1 by ring]

/-- For meromorphic g with any nonzero order, the two holomorphic horizontal
primitive combinations give a pole of order |ord g|+1 and an analytic
remainder. Which combination has the pole depends on the sign of ord g.
The branch with |ord g|=1 contradicts single-valuedness. -/
theorem physical_horizontal_pole_pair (Y : ℂ → Fin 3 → ℝ) {k : ℤ}
    (hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (immersionComplexCoefficient Y z))
    (hh : MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0)
    (ho : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ))
    (gm : MeromorphicAt (immersionGaussMap Y) 0)
    (go : meromorphicOrderAt (immersionGaussMap Y) 0=(k:WithTop ℤ)) (kn : k≠0)
    (P : Fin 3 → ℂ → ℂ) (dp : ∀ j : Fin 3, ∀ᶠ z in 𝓝[≠] (0:ℂ),
      (P j z).re=Y z j ∧ HasDerivAt (P j) (immersionComplexCoefficient Y z j) z) :
    ∃ A B : ℂ→ℂ, MeromorphicAt A 0 ∧
      meromorphicOrderAt A 0=((-((k.natAbs+1:ℕ):ℤ)):WithTop ℤ) ∧ AnalyticAt ℂ B 0 ∧
      ((fun z => (Y z 0:ℂ)+I*(Y z 1:ℂ)) =ᶠ[𝓝[≠] 0] (fun z=>A z+conj (B z)) ∨
       (fun z => conj ((Y z 0:ℂ)+I*(Y z 1:ℂ))) =ᶠ[𝓝[≠] 0] (fun z=>A z+conj (B z))) := by
  let H := fun z => immersionComplexCoefficient Y z 2
  let g := immersionGaussMap Y
  let U := fun z => (P 0 z + I*P 1 z)/2
  let V := fun z => (P 0 z - I*P 1 z)/2
  let u := fun z => ((-1/2:ℂ) • (g*H)) z
  let v := fun z => ((1/2:ℂ) • (H/g)) z
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z≠0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  have e : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt U (u z) z ∧ HasDerivAt V (v z) z ∧
      (Y z 0:ℂ)+I*(Y z 1:ℂ)=U z+conj (V z) := by
    filter_upwards [dp 0,dp 1,hn,never] with z h0 h1 null nz
    let p := immersionComplexCoefficient Y z
    obtain ⟨x,y⟩ := null_gauss_reconstruct null nz
    have getu : (p 0+I*p 1)/2=u z := by
      change _=(-1/2:ℂ)*(nullGauss p * p 2)
      change _ = p 0 at x
      change _ = p 1 at y
      rw [←x,←y]
      linear_combination ((1/nullGauss p+nullGauss p)*p 2/4)*Complex.I_sq
    have getv : (p 0-I*p 1)/2=v z := by
      change _=(1/2:ℂ)*(p 2 / nullGauss p)
      change _ = p 0 at x
      change _ = p 1 at y
      rw [←x,←y]
      simp only [div_eq_mul_inv]
      linear_combination (-(1/nullGauss p+nullGauss p)*p 2/4)*Complex.I_sq
    refine ⟨getu ▸ ((h0.2.add (h1.2.const_mul I)).div_const 2),getv ▸ ((h0.2.sub (h1.2.const_mul I)).div_const 2),?_⟩
    rw [←h0.1,←h1.1]
    dsimp only [U,V]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.conj_re,Complex.conj_im,
      Complex.I_mul_re,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  have du := e.mono fun _ h => h.1.differentiableAt
  have dv := e.mono fun _ h => h.2.1.differentiableAt
  have ue : deriv U =ᶠ[𝓝[≠] (0:ℂ)] u := e.mono fun _ h => h.1.deriv
  have ve : deriv V =ᶠ[𝓝[≠] (0:ℂ)] v := e.mono fun _ h => h.2.1.deriv
  have mum : MeromorphicAt u 0 := (gm.mul hh).const_smul _
  have mvm : MeromorphicAt v 0 := (hh.div gm).const_smul _
  have ou : meromorphicOrderAt (deriv U) 0=((k-2:ℤ):WithTop ℤ) := by
    calc
      _ = meromorphicOrderAt u 0 := meromorphicOrderAt_congr ue
      _ = meromorphicOrderAt (g*H) 0 := meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num : (-1/2:ℂ) ≠ 0)
      _ = _ := by rw [meromorphicOrderAt_mul gm hh,go,ho]; norm_cast
  have ov : meromorphicOrderAt (deriv V) 0=((-k-2:ℤ):WithTop ℤ) := by
    calc
      _ = meromorphicOrderAt v 0 := meromorphicOrderAt_congr ve
      _ = meromorphicOrderAt (H/g) 0 := meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num : (1/2:ℂ) ≠ 0)
      _ = _ := by rw [meromorphicOrderAt_div hh gm,go,ho]; norm_cast; omega
  rcases lt_or_gt_of_ne kn with neg|pos
  · have o : meromorphicOrderAt (deriv U) 0=((-(-k)-2:ℤ):WithTop ℤ) := by simpa using ou
    obtain ⟨ma,order,B,an,rep⟩ := dominant_horizontal_primitive (show 0< -k by omega) du dv
      (mum.congr ue.symm) (mvm.congr ve.symm) o ov
    have ab : (k.natAbs:ℤ) = -k := by rw [Int.natCast_natAbs,abs_of_neg neg]
    refine ⟨U,B,ma,by simpa [ab] using order,an,Or.inl ?_⟩
    filter_upwards [e,rep] with z eq r
    rw [eq.2.2,r]
  · obtain ⟨ma,order,B,an,rep⟩ := dominant_horizontal_primitive pos dv du
      (mvm.congr ve.symm) (mum.congr ue.symm) ov ou
    have ab : (k.natAbs:ℤ) = k := by rw [Int.natCast_natAbs,abs_of_pos pos]
    refine ⟨V,B,ma,by simpa [ab] using order,an,Or.inr ?_⟩
    filter_upwards [e,rep] with z eq r
    rw [eq.2.2,map_add,starRingEnd_self_apply,r,add_comm]

end TwoAxisHelicoid.Paper
