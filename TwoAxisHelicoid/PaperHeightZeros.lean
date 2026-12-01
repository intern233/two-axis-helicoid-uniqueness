import TwoAxisHelicoid.PaperHeightDifferential
import TwoAxisHelicoid.SymmetricHeightExactZeros

/-! Final-paper Definition-Lemma6.4: the actual normal has unit Gauss
norm on the entire vertical axis; the actual height form has exactly
two simple zeros in every allowed original marking. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 2400000

theorem paper_definition_lemma_6_4 {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∀ {t : ℝ} (ht : 0<t) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht)),
    J OnePoint.infty=0 → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    ∀ f g : M ≃ₜ M,
    (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) →
    (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) →
    (∀ q,J (f.onePointCongr q)=rhombicHorizontalReflection ht (J q)) →
    (∀ q,J (g.onePointCongr q)=rhombicVerticalReflection ht (J q)) →
    let X:=paperMarkedCover J
    let h:=fun z=>immersionComplexCoefficient X z 2
    ∀ c : ℝ,NormalizedHeightCoefficient ht h c →
    (∀ y : ℝ,I*(y:ℂ)∉(rhombicPeriodPair t ht).lattice →
      ‖stereoGauss (N (coordinateToEuclidean (X (I*y))))‖=1) ∧
    ((rhombicPeriodPair t ht).weierstrassP 1).re<Real.pi/t-(thetaEtaExpression t).re ∧
    ∃ a : ℝ,a∈Ioo (0:ℝ) 1 ∧
      (rhombicPeriodPair t ht).weierstrassP a=((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ) ∧ thetaG t a=0 ∧
      (∀ b∈Ioo (0:ℝ) 1,(rhombicPeriodPair t ht).weierstrassP b=
        ((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ) → b=a) ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,h z=0 ↔
        z-(a:ℂ)∈(rhombicPeriodPair t ht).lattice ∨ z+(a:ℂ)∈(rhombicPeriodPair t ht).lattice) ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,h z=0 → deriv h z≠0) ∧
      ∀ z∉(rhombicPeriodPair t ht).lattice,h z=I*(c:ℂ)*
        ((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a) := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  intro t ht J zero hol inv f g mf mg rf rg X h c form
  let L:=rhombicPeriodPair t ht
  let q:=puncturedImmersionCoefficient L X
  have hX:=paper_given_rhombic_cover_immersion standard.1.1 hS normal unit E hE ht J zero hol inv f g mf mg rf rg
  have hq:=hX.null_differential (fun _ hz=>rhombic_conj_mem ht hz)
  have eq (z : ℂ) (hz : z∉L.lattice) : q z 2=h z:=congrFun (puncturedImmersionCoefficient_eq hz) 2
  have loc (z : ℂ) (hz : z∉L.lattice) : (fun w=>q w 2) =ᶠ[𝓝 z] h :=
    Filter.mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hz) (fun w hw=>eq w hw)
  have fq : NormalizedHeightCoefficient ht (fun z=>q z 2) c:=⟨form.1,fun z hz=>(eq z hz).trans (form.2 z hz)⟩
  obtain ⟨a,ha,root,unique,bound,zeros,simple,full⟩ := symmetric_height_exact_zeros ht hq fq
  refine ⟨?_,bound,a,ha,root,?_,unique,?_,?_,?_⟩
  · intro y hy
    obtain ⟨mem,cross⟩ := paper_given_marked_tangent hS unit E hE J zero hol inv (I*y) hy
    have gauss:=(oriented_map_weierstrass (hX.differentiable _ hy) (hX.immersion _ hy) (unit _ mem) cross).2
    rw [gauss]
    change ‖nullGauss (immersionComplexCoefficient X (I*y))‖=1
    rw [← puncturedImmersionCoefficient_eq (X:=X) hy]
    apply symmetric_null_vertical_gauss_norm hq hy
    simp
  · rw [thetaG_eq_weierstrassP_of_pos ht ht a (real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])),root]
    have eta : thetaEtaExpression t=((thetaEtaExpression t).re:ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using thetaEtaExpression_real t
    rw [eta]
    simp only [Complex.ofReal_re]
    push_cast
    ring
  · intro z hz
    rw [← eq z hz]
    exact zeros z hz
  · intro z hz hz0
    rw [← (loc z hz).deriv_eq]
    exact simple z hz ((eq z hz).trans hz0)
  · intro z hz
    exact (eq z hz).symm.trans (full z hz)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_lemma_6_4
