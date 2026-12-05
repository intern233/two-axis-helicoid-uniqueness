import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import TwoAxisHelicoid.ComplexEndOnePointCharts
import Mathlib.Algebra.Polynomial.Roots
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Bornology
open scoped Topology ComplexConjugate

/-- At a pole of degree n the two complex values with a prescribed norm
and zero real part have at most 2n combined material preimages near the
puncture, uniformly in the prescribed norm. -/
theorem a_meromorphic_height_pole_in_an_actual_puncture_has_uniformly_bounded_combined_material_valence_at_zero_real_part_and_any_absolute_conjugate_value
    {M:Type*}[TopologicalSpace M](E:PuncturedComplexEnd M){H:ℂ→ℂ}
    (mer:MeromorphicAt H 0){n:ℕ}(np:0<n)
    (ord:meromorphicOrderAt H 0=((-(n:ℤ):ℤ):WithTop ℤ)):
    let G:=H ∘ E.coord
    Tendsto (fun p=>‖G p‖) (cocompact M) atTop ∧
    ∃U∈cocompact M,(∀x∈U,ContinuousAt G x) ∧
      ∀(b:ℝ){j:ℕ}(p:Fin j→M),Injective p→(∀i,p i∈U) →
        (∀i,(G (p i)).re=0 ∧ ‖G (p i)‖=b) → j≤2*n:=by
  classical
  intro G
  have src:∀ᶠ p in cocompact M,p∈E.coord.source:=by change E.coord.source∈cocompact M;simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  have chart:Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono fun _ hx=>E.coord_ne_zero hx⟩
  have neg:meromorphicOrderAt H 0<0:=by rw [ord];exact_mod_cast (show -(n:ℤ)<0 by omega)
  have inf:Tendsto H (𝓝[≠] (0:ℂ)) (cobounded ℂ):=tendsto_cobounded_of_meromorphicOrderAt_neg neg
  refine ⟨tendsto_norm_cobounded_atTop.comp (inf.comp chart),?_⟩
  obtain ⟨f,k,af,_,_,_,_,inv,power⟩:=meromorphic_pole_power_coordinate mer np ord
  have av:∀ᶠ z in 𝓝[≠] (0:ℂ),ContinuousAt H z:=by
    filter_upwards [mer.eventually_analyticAt] with z az
    exact az.continuousAt
  let U:={x:M|x∈E.coord.source ∧ k (f (E.coord x))=E.coord x ∧
    H (E.coord x)=((f (E.coord x))^n)⁻¹ ∧ ContinuousAt H (E.coord x)}
  have here:U∈cocompact M:=by
    filter_upwards [src,E.to_zero inv,chart power,chart av] with x sx ix px ax
    exact ⟨sx,ix,px,ax⟩
  refine ⟨U,here,fun x hx=>hx.2.2.2.comp (E.coord.continuousAt hx.1),?_⟩
  intro b j p inj inside values
  let w:Fin j→ℂ:=fun i=>f (E.coord (p i))
  have wi:Injective w:=by
    intro i t equal
    apply inj
    apply E.coord.injOn (inside i).1 (inside t).1
    exact (inside i).2.1.symm.trans ((congrArg k equal).trans (inside t).2.1)
  let c:ℂ:=(-((b:ℂ)^2))⁻¹
  let roots:=Polynomial.nthRootsFinset (2*n) c
  have image (i:Fin j): w i∈roots:=by
    have q:=values i
    let z:=G (p i)
    have zr:z.re=0:=q.1
    have pure:conj z= -z:=by apply Complex.ext <;> simp [zr]
    have squared:z^2= -((b:ℂ)^2):=by
      calc z^2= -(z*conj z):=by rw [pure];ring
           _= -((b:ℂ)^2):=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,q.2];push_cast;rfl
    have pw:(w i)^n=z⁻¹:=by change (f (E.coord (p i)))^n=(G (p i))⁻¹;rw [show G (p i)=((f (E.coord (p i)))^n)⁻¹ from (inside i).2.2.1,inv_inv]
    apply (Polynomial.mem_nthRootsFinset (by omega : 0<2*n) c).mpr
    rw [Nat.mul_comm 2 n,pow_mul,pw,inv_pow,squared]
  let e:Fin j → ↥roots :=fun i=>⟨w i,image i⟩
  have ni:Injective e:=fun _ _ eq=>wi (congrArg Subtype.val eq)
  have card:j≤roots.card:=by simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective e ni
  apply card.trans
  change (Polynomial.nthRootsFinset (2*n) c).card≤2*n
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_meromorphic_height_pole_in_an_actual_puncture_has_uniformly_bounded_combined_material_valence_at_zero_real_part_and_any_absolute_conjugate_value
